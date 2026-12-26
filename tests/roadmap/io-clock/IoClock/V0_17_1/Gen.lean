-- air2lean-profile: {"correspondence":"model","float_semantics":"ieee","io_model":"translated","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"x86_64","endian":"little","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":["64bit","cmov","cx8","fxsr","idivq_to_divl","macrofusion","mmx","nopl","slow_3ops_lea","slow_incdec","sse","sse2","vzeroupper","x87"],"float_mode":"per-instruction","name":"abi64-le-v1","pointer_bits":64,"schema":12,"target_triple":"x86_64-linux.5.10...7.2-musl","zig_version":"0.17.1"}}
-- air2lean-interfaces: {"ext":[{"field":"call0","type":"fn (?*anyopaque, Io.Clock) Io.Timestamp"}],"interfaces":[{"contract":"Zig.randomFillPre","interface":"std.Io","premise":"EXT-05","struct":"Io.VTable"}]}
import ZigLean


namespace IoClock.V0_17_1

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

structure Io_Duration where
  nanoseconds : BitVec 96
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io_Duration :=
  Zig.Enc.record 16 16 (fun (v : Io_Duration) => (v.nanoseconds)) (fun t => ({ nanoseconds := t } : Io_Duration)) (Zig.Enc.Parts.last 0 (Zig.intEncExt .little true 96))

structure Laps where
  a : Io_Duration
  b : Io_Duration
  total : Io_Duration
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Laps :=
  Zig.Enc.record 48 16 (fun (v : Laps) => (v.a, v.b, v.total)) (fun t => ({ a := t.1, b := t.2.1, total := t.2.2 } : Laps)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Io_Duration)) (Zig.Enc.Parts.cons 16 (inferInstance : Zig.Enc (Io_Duration)) (Zig.Enc.Parts.last 32 (inferInstance : Zig.Enc (Io_Duration)))))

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

structure Io_Mutex where
  state : atomic_Value_Io_Mutex_State
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io_Mutex :=
  Zig.Enc.record 4 4 (fun (v : Io_Mutex) => (v.state)) (fun t => ({ state := t } : Io_Mutex)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (atomic_Value_Io_Mutex_State)))

structure Io_Condition where
  state : atomic_Value_Io_Condition_State
  epoch : atomic_Value_u32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io_Condition :=
  Zig.Enc.record 8 4 (fun (v : Io_Condition) => (v.state, v.epoch)) (fun t => ({ state := t.1, epoch := t.2 } : Io_Condition)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (atomic_Value_Io_Condition_State)) (Zig.Enc.Parts.last 4 (inferInstance : Zig.Enc (atomic_Value_u32))))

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

structure Io where
  userdata : Option (Zig.Ptr)
  vtable : Zig.Ptr
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc Io :=
  Zig.Enc.record 16 8 (fun (v : Io) => (v.userdata, v.vtable)) (fun t => ({ userdata := t.1, vtable := t.2 } : Io)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (Option (Zig.Ptr))) (Zig.Enc.Parts.last 8 (inferInstance : Zig.Enc (Zig.Ptr))))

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

/-- The compilation's error numbering (the exporter's `error-table.air2lean`): code `i + 1` is `errorTable[i]`. -/
def errorTable : Array Zig.ErrName := #["ConcurrencyUnavailable", "Canceled", "InputOutput", "SystemResources", "IsDir", "ConnectionResetByPeer", "NotOpenForReading", "SocketUnconnected", "WouldBlock", "AccessDenied", "LockViolation", "Unexpected", "EndOfStream", "DiskQuota", "FileTooBig", "NoSpaceLeft", "DeviceBusy", "PermissionDenied", "BrokenPipe", "NotOpenForWriting", "NoDevice", "FileBusy", "ProcessFdQuotaExceeded", "SystemFdQuotaExceeded", "MessageOversize", "NetworkDown", "PortUnreachable", "ConnectionTimedOut", "NetworkUnreachable", "HostUnreachable", "ConnectionRefused", "AddressFamilyUnsupported", "FastOpenAlreadyInProgress", "SocketNotBound", "Timeout", "PathAlreadyExists", "SymLinkLoop", "LinkQuotaExceeded", "FileNotFound", "NotDir", "ReadOnlyFileSystem", "NetworkNotFound", "NameTooLong", "BadPathName", "PipeBusy", "AntivirusInterference", "FileLocksUnsupported", "Streaming", "OperationUnsupported", "FileSystem", "UnrecognizedVolume", "DirNotEmpty", "CrossDevice", "HardwareFailure", "NotLink", "UnsupportedReparsePointType", "Unseekable", "Unimplemented", "CorruptedData", "ReadFailed", "NotTerminalDevice", "NonResizable", "LockedMemoryLimitExceeded", "OutOfMemory", "ProcessNotFound", "CurrentDirUnlinked", "PathExceedsLimit", "InvalidWtf8", "InvalidExe", "InvalidBatchScriptArg", "ResourceLimitReached", "InvalidUserId", "InvalidProcessGroupId", "InvalidName", "ProcessAlreadyExec", "UnsupportedOperation", "EnvironmentVariableMissing", "UnrecognizedFormat", "ClockUnavailable", "EntropyUnavailable", "AddressInUse", "AddressUnavailable", "ProtocolUnsupportedBySystem", "ProtocolUnsupportedByAddressFamily", "SocketModeUnsupported", "OptionUnsupported", "SocketNotListening", "ConnectionAborted", "BlockedByFirewall", "ProtocolFailure", "ConnectionPending", "InterfaceNotFound", "UnknownHostName", "ResolvConfParseFailed", "InvalidDnsARecord", "InvalidDnsAAAARecord", "InvalidDnsCnameRecord", "NameServerFailure", "NoAddressReturned", "DetectingNetworkConfigurationFailed", "Unsupported", "WriteFailed", "Closed", "Overflow", "InvalidDebugInfo", "MissingDebugInfo", "UnsupportedDebugInfo", "StreamTooLong", "NoSymtab", "NoStrtab", "BadSymtab", "TruncatedElfFile", "InvalidCompressedSection", "InvalidElfMagic", "InvalidElfVersion", "InvalidElfClass", "InvalidElfEndian", "MemoryMappingNotSupported", "CrcMismatch", "InvalidCharacter", "MappingAlreadyExists", "BadGzipHeader", "BadZlibHeader", "WrongGzipChecksum", "WrongGzipSize", "WrongZlibChecksum", "InvalidCode", "InvalidMatch", "WrongStoredBlockNlen", "InvalidBlockType", "InvalidDynamicBlockHeader", "OversubscribedHuffmanTree", "IncompleteHuffmanTree", "MissingEndOfBlockCode", "UnsupportedAddrSize", "UnimplementedUserOpcode", "InvalidOpcode", "InvalidOperation", "InvalidOperand", "InvalidRegister", "UnsupportedRegister", "UnsupportedDwarfVersion", "UnsupportedAugmentation", "IncompatibleRegisterSize", "UnimplementedExpressionCall", "UnimplementedOpcode", "UnimplementedTypedComparison", "UnimplementedTypeConversion", "UnknownExpressionOpcode", "IncompleteExpressionContext", "InvalidCFAOpcode", "InvalidExpression", "InvalidFrameBase", "InvalidIntegralTypeSize", "InvalidSubExpression", "InvalidTypeLength", "TruncatedIntegralType", "DivisionByZero", "WindowTooSmall", "ParseFailed", "UnresolvedScope", "InvalidEnd", "Incomplete", "NonCanonical", "InvalidDnsPacket", "InvalidHostName", "SectionOversize", "ThreadQuotaExceeded", "SizeTooSmall", "InvalidSyscallParameters"]

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := [
  -- 0: Io.Threaded.crashHandler
  (#[.undef], 1, .constGlobal),
  -- 1: Io.Threaded.async
  (#[.undef], 1, .constGlobal),
  -- 2: Io.Threaded.concurrent
  (#[.undef], 1, .constGlobal),
  -- 3: Io.Threaded.await
  (#[.undef], 1, .constGlobal),
  -- 4: Io.Threaded.cancel
  (#[.undef], 1, .constGlobal),
  -- 5: Io.Threaded.groupAsync
  (#[.undef], 1, .constGlobal),
  -- 6: Io.Threaded.groupConcurrent
  (#[.undef], 1, .constGlobal),
  -- 7: Io.Threaded.groupAwait
  (#[.undef], 1, .constGlobal),
  -- 8: Io.Threaded.groupCancel
  (#[.undef], 1, .constGlobal),
  -- 9: Io.Threaded.recancel
  (#[.undef], 1, .constGlobal),
  -- 10: Io.Threaded.swapCancelProtection
  (#[.undef], 1, .constGlobal),
  -- 11: Io.Threaded.checkCancel
  (#[.undef], 1, .constGlobal),
  -- 12: Io.Threaded.futexWait
  (#[.undef], 1, .constGlobal),
  -- 13: Io.Threaded.futexWaitUncancelable
  (#[.undef], 1, .constGlobal),
  -- 14: Io.Threaded.futexWake
  (#[.undef], 1, .constGlobal),
  -- 15: Io.Threaded.operate
  (#[.undef], 1, .constGlobal),
  -- 16: Io.Threaded.batchAwaitAsync
  (#[.undef], 1, .constGlobal),
  -- 17: Io.Threaded.batchAwaitConcurrent
  (#[.undef], 1, .constGlobal),
  -- 18: Io.Threaded.batchCancel
  (#[.undef], 1, .constGlobal),
  -- 19: Io.Threaded.dirCreateDirPosix
  (#[.undef], 1, .constGlobal),
  -- 20: Io.Threaded.dirCreateDirPath
  (#[.undef], 1, .constGlobal),
  -- 21: Io.Threaded.dirCreateDirPathOpenPosix
  (#[.undef], 1, .constGlobal),
  -- 22: Io.Threaded.dirOpenDirPosix
  (#[.undef], 1, .constGlobal),
  -- 23: Io.Threaded.dirStat
  (#[.undef], 1, .constGlobal),
  -- 24: Io.Threaded.dirStatFileLinux
  (#[.undef], 1, .constGlobal),
  -- 25: Io.Threaded.dirAccessPosix
  (#[.undef], 1, .constGlobal),
  -- 26: Io.Threaded.dirCreateFilePosix
  (#[.undef], 1, .constGlobal),
  -- 27: Io.Threaded.dirCreateFileAtomic
  (#[.undef], 1, .constGlobal),
  -- 28: Io.Threaded.dirOpenFilePosix
  (#[.undef], 1, .constGlobal),
  -- 29: Io.Threaded.dirClose
  (#[.undef], 1, .constGlobal),
  -- 30: Io.Threaded.dirReadLinux
  (#[.undef], 1, .constGlobal),
  -- 31: Io.Threaded.dirRealPathPosix
  (#[.undef], 1, .constGlobal),
  -- 32: Io.Threaded.dirRealPathFilePosix
  (#[.undef], 1, .constGlobal),
  -- 33: Io.Threaded.dirDeleteFilePosix
  (#[.undef], 1, .constGlobal),
  -- 34: Io.Threaded.dirDeleteDirPosix
  (#[.undef], 1, .constGlobal),
  -- 35: Io.Threaded.dirRenamePosix
  (#[.undef], 1, .constGlobal),
  -- 36: Io.Threaded.dirRenamePreserve
  (#[.undef], 1, .constGlobal),
  -- 37: Io.Threaded.dirSymLinkPosix
  (#[.undef], 1, .constGlobal),
  -- 38: Io.Threaded.dirReadLink
  (#[.undef], 1, .constGlobal),
  -- 39: Io.Threaded.dirSetOwnerPosix
  (#[.undef], 1, .constGlobal),
  -- 40: Io.Threaded.dirSetFileOwner
  (#[.undef], 1, .constGlobal),
  -- 41: Io.Threaded.dirSetPermissionsPosix
  (#[.undef], 1, .constGlobal),
  -- 42: Io.Threaded.dirSetFilePermissions
  (#[.undef], 1, .constGlobal),
  -- 43: Io.Threaded.dirSetTimestamps
  (#[.undef], 1, .constGlobal),
  -- 44: Io.Threaded.dirHardLink
  (#[.undef], 1, .constGlobal),
  -- 45: Io.Threaded.fileStatLinux
  (#[.undef], 1, .constGlobal),
  -- 46: Io.Threaded.fileLength
  (#[.undef], 1, .constGlobal),
  -- 47: Io.Threaded.fileClose
  (#[.undef], 1, .constGlobal),
  -- 48: Io.Threaded.fileWritePositional
  (#[.undef], 1, .constGlobal),
  -- 49: Io.Threaded.fileWriteFileStreaming
  (#[.undef], 1, .constGlobal),
  -- 50: Io.Threaded.fileWriteFilePositional
  (#[.undef], 1, .constGlobal),
  -- 51: Io.Threaded.fileReadPositional
  (#[.undef], 1, .constGlobal),
  -- 52: Io.Threaded.fileSeekBy
  (#[.undef], 1, .constGlobal),
  -- 53: Io.Threaded.fileSeekTo
  (#[.undef], 1, .constGlobal),
  -- 54: Io.Threaded.fileSyncPosix
  (#[.undef], 1, .constGlobal),
  -- 55: Io.Threaded.fileIsTty
  (#[.undef], 1, .constGlobal),
  -- 56: Io.Threaded.fileEnableAnsiEscapeCodes
  (#[.undef], 1, .constGlobal),
  -- 57: Io.Threaded.fileSupportsAnsiEscapeCodes
  (#[.undef], 1, .constGlobal),
  -- 58: Io.Threaded.fileSetLength
  (#[.undef], 1, .constGlobal),
  -- 59: Io.Threaded.fileSetOwner
  (#[.undef], 1, .constGlobal),
  -- 60: Io.Threaded.fileSetPermissions
  (#[.undef], 1, .constGlobal),
  -- 61: Io.Threaded.fileSetTimestamps
  (#[.undef], 1, .constGlobal),
  -- 62: Io.Threaded.fileLock
  (#[.undef], 1, .constGlobal),
  -- 63: Io.Threaded.fileTryLock
  (#[.undef], 1, .constGlobal),
  -- 64: Io.Threaded.fileUnlock
  (#[.undef], 1, .constGlobal),
  -- 65: Io.Threaded.fileDowngradeLock
  (#[.undef], 1, .constGlobal),
  -- 66: Io.Threaded.fileRealPathPosix
  (#[.undef], 1, .constGlobal),
  -- 67: Io.Threaded.fileHardLink
  (#[.undef], 1, .constGlobal),
  -- 68: Io.Threaded.fileMemoryMapCreate
  (#[.undef], 1, .constGlobal),
  -- 69: Io.Threaded.fileMemoryMapDestroy
  (#[.undef], 1, .constGlobal),
  -- 70: Io.Threaded.fileMemoryMapSetLength
  (#[.undef], 1, .constGlobal),
  -- 71: Io.Threaded.fileMemoryMapRead
  (#[.undef], 1, .constGlobal),
  -- 72: Io.Threaded.fileMemoryMapWrite
  (#[.undef], 1, .constGlobal),
  -- 73: Io.Threaded.processExecutableOpen
  (#[.undef], 1, .constGlobal),
  -- 74: Io.Threaded.processExecutablePath
  (#[.undef], 1, .constGlobal),
  -- 75: Io.Threaded.lockStderr
  (#[.undef], 1, .constGlobal),
  -- 76: Io.Threaded.tryLockStderr
  (#[.undef], 1, .constGlobal),
  -- 77: Io.Threaded.unlockStderr
  (#[.undef], 1, .constGlobal),
  -- 78: Io.Threaded.processCurrentPath
  (#[.undef], 1, .constGlobal),
  -- 79: Io.Threaded.processSetCurrentDir
  (#[.undef], 1, .constGlobal),
  -- 80: Io.Threaded.processSetCurrentPath
  (#[.undef], 1, .constGlobal),
  -- 81: Io.Threaded.processReplace
  (#[.undef], 1, .constGlobal),
  -- 82: Io.Threaded.processSpawnPosix
  (#[.undef], 1, .constGlobal),
  -- 83: Io.Threaded.childWait
  (#[.undef], 1, .constGlobal),
  -- 84: Io.Threaded.childKill
  (#[.undef], 1, .constGlobal),
  -- 85: Io.Threaded.progressParentFile
  (#[.undef], 1, .constGlobal),
  -- 86: Io.Threaded.inheritParentDir
  (#[.undef], 1, .constGlobal),
  -- 87: Io.Threaded.inheritParentFile
  (#[.undef], 1, .constGlobal),
  -- 88: Io.Threaded.now
  (#[.undef], 1, .constGlobal),
  -- 89: Io.Threaded.clockResolution
  (#[.undef], 1, .constGlobal),
  -- 90: Io.Threaded.sleep
  (#[.undef], 1, .constGlobal),
  -- 91: Io.Threaded.random
  (#[.undef], 1, .constGlobal),
  -- 92: Io.Threaded.randomSecure
  (#[.undef], 1, .constGlobal),
  -- 93: Io.Threaded.netListenIpPosix
  (#[.undef], 1, .constGlobal),
  -- 94: Io.Threaded.netAcceptPosix
  (#[.undef], 1, .constGlobal),
  -- 95: Io.Threaded.netBindIpPosix
  (#[.undef], 1, .constGlobal),
  -- 96: Io.Threaded.netConnectIpPosix
  (#[.undef], 1, .constGlobal),
  -- 97: Io.Threaded.netListenUnixPosix
  (#[.undef], 1, .constGlobal),
  -- 98: Io.Threaded.netConnectUnixPosix
  (#[.undef], 1, .constGlobal),
  -- 99: Io.Threaded.netSocketCreatePair
  (#[.undef], 1, .constGlobal),
  -- 100: Io.Threaded.netWriteFile
  (#[.undef], 1, .constGlobal),
  -- 101: Io.Threaded.netClose
  (#[.undef], 1, .constGlobal),
  -- 102: Io.Threaded.netShutdownPosix
  (#[.undef], 1, .constGlobal),
  -- 103: Io.Threaded.netInterfaceNameResolve
  (#[.undef], 1, .constGlobal),
  -- 104: Io.Threaded.netInterfaceName
  (#[.undef], 1, .constGlobal),
  -- 105: Io.Threaded.netLookup
  (#[.undef], 1, .constGlobal),
  -- 106: ioclock.wall_vtable
  (Zig.Enc.encode (({ crashHandler := (⟨some 107, 0⟩ : Zig.Ptr), async := (⟨some 108, 0⟩ : Zig.Ptr), concurrent := (⟨some 109, 0⟩ : Zig.Ptr), await := (⟨some 110, 0⟩ : Zig.Ptr), cancel := (⟨some 111, 0⟩ : Zig.Ptr), groupAsync := (⟨some 112, 0⟩ : Zig.Ptr), groupConcurrent := (⟨some 113, 0⟩ : Zig.Ptr), groupAwait := (⟨some 114, 0⟩ : Zig.Ptr), groupCancel := (⟨some 115, 0⟩ : Zig.Ptr), recancel := (⟨some 116, 0⟩ : Zig.Ptr), swapCancelProtection := (⟨some 117, 0⟩ : Zig.Ptr), checkCancel := (⟨some 118, 0⟩ : Zig.Ptr), futexWait := (⟨some 119, 0⟩ : Zig.Ptr), futexWaitUncancelable := (⟨some 120, 0⟩ : Zig.Ptr), futexWake := (⟨some 121, 0⟩ : Zig.Ptr), operate := (⟨some 122, 0⟩ : Zig.Ptr), batchAwaitAsync := (⟨some 123, 0⟩ : Zig.Ptr), batchAwaitConcurrent := (⟨some 124, 0⟩ : Zig.Ptr), batchCancel := (⟨some 125, 0⟩ : Zig.Ptr), dirCreateDir := (⟨some 126, 0⟩ : Zig.Ptr), dirCreateDirPath := (⟨some 127, 0⟩ : Zig.Ptr), dirCreateDirPathOpen := (⟨some 128, 0⟩ : Zig.Ptr), dirOpenDir := (⟨some 129, 0⟩ : Zig.Ptr), dirStat := (⟨some 130, 0⟩ : Zig.Ptr), dirStatFile := (⟨some 131, 0⟩ : Zig.Ptr), dirAccess := (⟨some 132, 0⟩ : Zig.Ptr), dirCreateFile := (⟨some 133, 0⟩ : Zig.Ptr), dirCreateFileAtomic := (⟨some 134, 0⟩ : Zig.Ptr), dirOpenFile := (⟨some 135, 0⟩ : Zig.Ptr), dirClose := (⟨some 136, 0⟩ : Zig.Ptr), dirRead := (⟨some 137, 0⟩ : Zig.Ptr), dirRealPath := (⟨some 138, 0⟩ : Zig.Ptr), dirRealPathFile := (⟨some 139, 0⟩ : Zig.Ptr), dirDeleteFile := (⟨some 140, 0⟩ : Zig.Ptr), dirDeleteDir := (⟨some 141, 0⟩ : Zig.Ptr), dirRename := (⟨some 142, 0⟩ : Zig.Ptr), dirRenamePreserve := (⟨some 143, 0⟩ : Zig.Ptr), dirSymLink := (⟨some 144, 0⟩ : Zig.Ptr), dirReadLink := (⟨some 145, 0⟩ : Zig.Ptr), dirSetOwner := (⟨some 146, 0⟩ : Zig.Ptr), dirSetFileOwner := (⟨some 147, 0⟩ : Zig.Ptr), dirSetPermissions := (⟨some 148, 0⟩ : Zig.Ptr), dirSetFilePermissions := (⟨some 149, 0⟩ : Zig.Ptr), dirSetTimestamps := (⟨some 150, 0⟩ : Zig.Ptr), dirHardLink := (⟨some 151, 0⟩ : Zig.Ptr), fileStat := (⟨some 152, 0⟩ : Zig.Ptr), fileLength := (⟨some 153, 0⟩ : Zig.Ptr), fileClose := (⟨some 154, 0⟩ : Zig.Ptr), fileWritePositional := (⟨some 155, 0⟩ : Zig.Ptr), fileWriteFileStreaming := (⟨some 156, 0⟩ : Zig.Ptr), fileWriteFilePositional := (⟨some 157, 0⟩ : Zig.Ptr), fileReadPositional := (⟨some 158, 0⟩ : Zig.Ptr), fileSeekBy := (⟨some 159, 0⟩ : Zig.Ptr), fileSeekTo := (⟨some 160, 0⟩ : Zig.Ptr), fileSync := (⟨some 161, 0⟩ : Zig.Ptr), fileIsTty := (⟨some 162, 0⟩ : Zig.Ptr), fileEnableAnsiEscapeCodes := (⟨some 163, 0⟩ : Zig.Ptr), fileSupportsAnsiEscapeCodes := (⟨some 164, 0⟩ : Zig.Ptr), fileSetLength := (⟨some 165, 0⟩ : Zig.Ptr), fileSetOwner := (⟨some 166, 0⟩ : Zig.Ptr), fileSetPermissions := (⟨some 167, 0⟩ : Zig.Ptr), fileSetTimestamps := (⟨some 168, 0⟩ : Zig.Ptr), fileLock := (⟨some 169, 0⟩ : Zig.Ptr), fileTryLock := (⟨some 170, 0⟩ : Zig.Ptr), fileUnlock := (⟨some 171, 0⟩ : Zig.Ptr), fileDowngradeLock := (⟨some 172, 0⟩ : Zig.Ptr), fileRealPath := (⟨some 173, 0⟩ : Zig.Ptr), fileHardLink := (⟨some 174, 0⟩ : Zig.Ptr), fileMemoryMapCreate := (⟨some 175, 0⟩ : Zig.Ptr), fileMemoryMapDestroy := (⟨some 176, 0⟩ : Zig.Ptr), fileMemoryMapSetLength := (⟨some 177, 0⟩ : Zig.Ptr), fileMemoryMapRead := (⟨some 178, 0⟩ : Zig.Ptr), fileMemoryMapWrite := (⟨some 179, 0⟩ : Zig.Ptr), processExecutableOpen := (⟨some 180, 0⟩ : Zig.Ptr), processExecutablePath := (⟨some 181, 0⟩ : Zig.Ptr), lockStderr := (⟨some 182, 0⟩ : Zig.Ptr), tryLockStderr := (⟨some 183, 0⟩ : Zig.Ptr), unlockStderr := (⟨some 184, 0⟩ : Zig.Ptr), processCurrentPath := (⟨some 185, 0⟩ : Zig.Ptr), processSetCurrentDir := (⟨some 186, 0⟩ : Zig.Ptr), processSetCurrentPath := (⟨some 187, 0⟩ : Zig.Ptr), processReplace := (⟨some 188, 0⟩ : Zig.Ptr), processSpawn := (⟨some 189, 0⟩ : Zig.Ptr), childWait := (⟨some 190, 0⟩ : Zig.Ptr), childKill := (⟨some 191, 0⟩ : Zig.Ptr), progressParentFile := (⟨some 192, 0⟩ : Zig.Ptr), inheritParentDir := (⟨some 193, 0⟩ : Zig.Ptr), inheritParentFile := (⟨some 194, 0⟩ : Zig.Ptr), now := (⟨some 195, 0⟩ : Zig.Ptr), clockResolution := (⟨some 196, 0⟩ : Zig.Ptr), sleep := (⟨some 197, 0⟩ : Zig.Ptr), random := (⟨some 198, 0⟩ : Zig.Ptr), randomSecure := (⟨some 199, 0⟩ : Zig.Ptr), netListenIp := (⟨some 200, 0⟩ : Zig.Ptr), netAccept := (⟨some 201, 0⟩ : Zig.Ptr), netBindIp := (⟨some 202, 0⟩ : Zig.Ptr), netConnectIp := (⟨some 203, 0⟩ : Zig.Ptr), netListenUnix := (⟨some 204, 0⟩ : Zig.Ptr), netConnectUnix := (⟨some 205, 0⟩ : Zig.Ptr), netSocketCreatePair := (⟨some 206, 0⟩ : Zig.Ptr), netWriteFile := (⟨some 207, 0⟩ : Zig.Ptr), netClose := (⟨some 208, 0⟩ : Zig.Ptr), netShutdown := (⟨some 209, 0⟩ : Zig.Ptr), netInterfaceNameResolve := (⟨some 210, 0⟩ : Zig.Ptr), netInterfaceName := (⟨some 211, 0⟩ : Zig.Ptr), netLookup := (⟨some 212, 0⟩ : Zig.Ptr) } : Io_VTable) : Io_VTable), 8, .constGlobal),
  -- 107: Io.noCrashHandler
  (#[.undef], 1, .constGlobal),
  -- 108: Io.noAsync
  (#[.undef], 1, .constGlobal),
  -- 109: Io.failingConcurrent
  (#[.undef], 1, .constGlobal),
  -- 110: Io.unreachableAwait
  (#[.undef], 1, .constGlobal),
  -- 111: Io.unreachableCancel
  (#[.undef], 1, .constGlobal),
  -- 112: Io.noGroupAsync
  (#[.undef], 1, .constGlobal),
  -- 113: Io.failingGroupConcurrent
  (#[.undef], 1, .constGlobal),
  -- 114: Io.unreachableGroupAwait
  (#[.undef], 1, .constGlobal),
  -- 115: Io.unreachableGroupCancel
  (#[.undef], 1, .constGlobal),
  -- 116: Io.unreachableRecancel
  (#[.undef], 1, .constGlobal),
  -- 117: Io.unreachableSwapCancelProtection
  (#[.undef], 1, .constGlobal),
  -- 118: Io.unreachableCheckCancel
  (#[.undef], 1, .constGlobal),
  -- 119: Io.noFutexWait
  (#[.undef], 1, .constGlobal),
  -- 120: Io.noFutexWaitUncancelable
  (#[.undef], 1, .constGlobal),
  -- 121: Io.noFutexWake
  (#[.undef], 1, .constGlobal),
  -- 122: Io.failingOperate
  (#[.undef], 1, .constGlobal),
  -- 123: Io.unreachableBatchAwaitAsync
  (#[.undef], 1, .constGlobal),
  -- 124: Io.unreachableBatchAwaitConcurrent
  (#[.undef], 1, .constGlobal),
  -- 125: Io.unreachableBatchCancel
  (#[.undef], 1, .constGlobal),
  -- 126: Io.failingDirCreateDir
  (#[.undef], 1, .constGlobal),
  -- 127: Io.failingDirCreateDirPath
  (#[.undef], 1, .constGlobal),
  -- 128: Io.failingDirCreateDirPathOpen
  (#[.undef], 1, .constGlobal),
  -- 129: Io.failingDirOpenDir
  (#[.undef], 1, .constGlobal),
  -- 130: Io.failingDirStat
  (#[.undef], 1, .constGlobal),
  -- 131: Io.failingDirStatFile
  (#[.undef], 1, .constGlobal),
  -- 132: Io.failingDirAccess
  (#[.undef], 1, .constGlobal),
  -- 133: Io.failingDirCreateFile
  (#[.undef], 1, .constGlobal),
  -- 134: Io.failingDirCreateFileAtomic
  (#[.undef], 1, .constGlobal),
  -- 135: Io.failingDirOpenFile
  (#[.undef], 1, .constGlobal),
  -- 136: Io.unreachableDirClose
  (#[.undef], 1, .constGlobal),
  -- 137: Io.noDirRead
  (#[.undef], 1, .constGlobal),
  -- 138: Io.failingDirRealPath
  (#[.undef], 1, .constGlobal),
  -- 139: Io.failingDirRealPathFile
  (#[.undef], 1, .constGlobal),
  -- 140: Io.failingDirDeleteFile
  (#[.undef], 1, .constGlobal),
  -- 141: Io.failingDirDeleteDir
  (#[.undef], 1, .constGlobal),
  -- 142: Io.failingDirRename
  (#[.undef], 1, .constGlobal),
  -- 143: Io.failingDirRenamePreserve
  (#[.undef], 1, .constGlobal),
  -- 144: Io.failingDirSymLink
  (#[.undef], 1, .constGlobal),
  -- 145: Io.failingDirReadLink
  (#[.undef], 1, .constGlobal),
  -- 146: Io.failingDirSetOwner
  (#[.undef], 1, .constGlobal),
  -- 147: Io.failingDirSetFileOwner
  (#[.undef], 1, .constGlobal),
  -- 148: Io.failingDirSetPermissions
  (#[.undef], 1, .constGlobal),
  -- 149: Io.failingDirSetFilePermissions
  (#[.undef], 1, .constGlobal),
  -- 150: Io.noDirSetTimestamps
  (#[.undef], 1, .constGlobal),
  -- 151: Io.failingDirHardLink
  (#[.undef], 1, .constGlobal),
  -- 152: Io.failingFileStat
  (#[.undef], 1, .constGlobal),
  -- 153: Io.failingFileLength
  (#[.undef], 1, .constGlobal),
  -- 154: Io.unreachableFileClose
  (#[.undef], 1, .constGlobal),
  -- 155: Io.failingFileWritePositional
  (#[.undef], 1, .constGlobal),
  -- 156: Io.noFileWriteFileStreaming
  (#[.undef], 1, .constGlobal),
  -- 157: Io.noFileWriteFilePositional
  (#[.undef], 1, .constGlobal),
  -- 158: Io.failingFileReadPositional
  (#[.undef], 1, .constGlobal),
  -- 159: Io.failingFileSeekBy
  (#[.undef], 1, .constGlobal),
  -- 160: Io.failingFileSeekTo
  (#[.undef], 1, .constGlobal),
  -- 161: Io.failingFileSync
  (#[.undef], 1, .constGlobal),
  -- 162: Io.unreachableFileIsTty
  (#[.undef], 1, .constGlobal),
  -- 163: Io.unreachableFileEnableAnsiEscapeCodes
  (#[.undef], 1, .constGlobal),
  -- 164: Io.unreachableFileSupportsAnsiEscapeCodes
  (#[.undef], 1, .constGlobal),
  -- 165: Io.failingFileSetLength
  (#[.undef], 1, .constGlobal),
  -- 166: Io.failingFileSetOwner
  (#[.undef], 1, .constGlobal),
  -- 167: Io.failingFileSetPermissions
  (#[.undef], 1, .constGlobal),
  -- 168: Io.noFileSetTimestamps
  (#[.undef], 1, .constGlobal),
  -- 169: Io.failingFileLock
  (#[.undef], 1, .constGlobal),
  -- 170: Io.failingFileTryLock
  (#[.undef], 1, .constGlobal),
  -- 171: Io.unreachableFileUnlock
  (#[.undef], 1, .constGlobal),
  -- 172: Io.failingFileDowngradeLock
  (#[.undef], 1, .constGlobal),
  -- 173: Io.failingFileRealPath
  (#[.undef], 1, .constGlobal),
  -- 174: Io.failingFileHardLink
  (#[.undef], 1, .constGlobal),
  -- 175: Io.failingFileMemoryMapCreate
  (#[.undef], 1, .constGlobal),
  -- 176: Io.unreachableFileMemoryMapDestroy
  (#[.undef], 1, .constGlobal),
  -- 177: Io.unreachableFileMemoryMapSetLength
  (#[.undef], 1, .constGlobal),
  -- 178: Io.unreachableFileMemoryMapRead
  (#[.undef], 1, .constGlobal),
  -- 179: Io.unreachableFileMemoryMapWrite
  (#[.undef], 1, .constGlobal),
  -- 180: Io.failingProcessExecutableOpen
  (#[.undef], 1, .constGlobal),
  -- 181: Io.failingProcessExecutablePath
  (#[.undef], 1, .constGlobal),
  -- 182: Io.unreachableLockStderr
  (#[.undef], 1, .constGlobal),
  -- 183: Io.noTryLockStderr
  (#[.undef], 1, .constGlobal),
  -- 184: Io.unreachableUnlockStderr
  (#[.undef], 1, .constGlobal),
  -- 185: Io.failingProcessCurrentPath
  (#[.undef], 1, .constGlobal),
  -- 186: Io.failingProcessSetCurrentDir
  (#[.undef], 1, .constGlobal),
  -- 187: Io.failingProcessSetCurrentPath
  (#[.undef], 1, .constGlobal),
  -- 188: Io.failingProcessReplace
  (#[.undef], 1, .constGlobal),
  -- 189: Io.failingProcessSpawn
  (#[.undef], 1, .constGlobal),
  -- 190: Io.unreachableChildWait
  (#[.undef], 1, .constGlobal),
  -- 191: Io.unreachableChildKill
  (#[.undef], 1, .constGlobal),
  -- 192: Io.failingProgressParentFile
  (#[.undef], 1, .constGlobal),
  -- 193: Io.failingInheritParentDir
  (#[.undef], 1, .constGlobal),
  -- 194: Io.failingInheritParentFile
  (#[.undef], 1, .constGlobal),
  -- 195: ioclock.wallNow
  (#[.undef], 1, .constGlobal),
  -- 196: Io.failingClockResolution
  (#[.undef], 1, .constGlobal),
  -- 197: Io.noSleep
  (#[.undef], 1, .constGlobal),
  -- 198: Io.noRandom
  (#[.undef], 1, .constGlobal),
  -- 199: Io.failingRandomSecure
  (#[.undef], 1, .constGlobal),
  -- 200: Io.failingNetListenIp
  (#[.undef], 1, .constGlobal),
  -- 201: Io.failingNetAccept
  (#[.undef], 1, .constGlobal),
  -- 202: Io.failingNetBindIp
  (#[.undef], 1, .constGlobal),
  -- 203: Io.failingNetConnectIp
  (#[.undef], 1, .constGlobal),
  -- 204: Io.failingNetListenUnix
  (#[.undef], 1, .constGlobal),
  -- 205: Io.failingNetConnectUnix
  (#[.undef], 1, .constGlobal),
  -- 206: Io.failingNetSocketCreatePair
  (#[.undef], 1, .constGlobal),
  -- 207: Io.failingNetWriteFile
  (#[.undef], 1, .constGlobal),
  -- 208: Io.unreachableNetClose
  (#[.undef], 1, .constGlobal),
  -- 209: Io.failingNetShutdown
  (#[.undef], 1, .constGlobal),
  -- 210: Io.failingNetInterfaceNameResolve
  (#[.undef], 1, .constGlobal),
  -- 211: Io.unreachableNetInterfaceName
  (#[.undef], 1, .constGlobal),
  -- 212: Io.failingNetLookup
  (#[.undef], 1, .constGlobal),
  -- 213: a constant
  (Zig.Enc.encode (({ crashHandler := (⟨some 0, 0⟩ : Zig.Ptr), async := (⟨some 1, 0⟩ : Zig.Ptr), concurrent := (⟨some 2, 0⟩ : Zig.Ptr), await := (⟨some 3, 0⟩ : Zig.Ptr), cancel := (⟨some 4, 0⟩ : Zig.Ptr), groupAsync := (⟨some 5, 0⟩ : Zig.Ptr), groupConcurrent := (⟨some 6, 0⟩ : Zig.Ptr), groupAwait := (⟨some 7, 0⟩ : Zig.Ptr), groupCancel := (⟨some 8, 0⟩ : Zig.Ptr), recancel := (⟨some 9, 0⟩ : Zig.Ptr), swapCancelProtection := (⟨some 10, 0⟩ : Zig.Ptr), checkCancel := (⟨some 11, 0⟩ : Zig.Ptr), futexWait := (⟨some 12, 0⟩ : Zig.Ptr), futexWaitUncancelable := (⟨some 13, 0⟩ : Zig.Ptr), futexWake := (⟨some 14, 0⟩ : Zig.Ptr), operate := (⟨some 15, 0⟩ : Zig.Ptr), batchAwaitAsync := (⟨some 16, 0⟩ : Zig.Ptr), batchAwaitConcurrent := (⟨some 17, 0⟩ : Zig.Ptr), batchCancel := (⟨some 18, 0⟩ : Zig.Ptr), dirCreateDir := (⟨some 19, 0⟩ : Zig.Ptr), dirCreateDirPath := (⟨some 20, 0⟩ : Zig.Ptr), dirCreateDirPathOpen := (⟨some 21, 0⟩ : Zig.Ptr), dirOpenDir := (⟨some 22, 0⟩ : Zig.Ptr), dirStat := (⟨some 23, 0⟩ : Zig.Ptr), dirStatFile := (⟨some 24, 0⟩ : Zig.Ptr), dirAccess := (⟨some 25, 0⟩ : Zig.Ptr), dirCreateFile := (⟨some 26, 0⟩ : Zig.Ptr), dirCreateFileAtomic := (⟨some 27, 0⟩ : Zig.Ptr), dirOpenFile := (⟨some 28, 0⟩ : Zig.Ptr), dirClose := (⟨some 29, 0⟩ : Zig.Ptr), dirRead := (⟨some 30, 0⟩ : Zig.Ptr), dirRealPath := (⟨some 31, 0⟩ : Zig.Ptr), dirRealPathFile := (⟨some 32, 0⟩ : Zig.Ptr), dirDeleteFile := (⟨some 33, 0⟩ : Zig.Ptr), dirDeleteDir := (⟨some 34, 0⟩ : Zig.Ptr), dirRename := (⟨some 35, 0⟩ : Zig.Ptr), dirRenamePreserve := (⟨some 36, 0⟩ : Zig.Ptr), dirSymLink := (⟨some 37, 0⟩ : Zig.Ptr), dirReadLink := (⟨some 38, 0⟩ : Zig.Ptr), dirSetOwner := (⟨some 39, 0⟩ : Zig.Ptr), dirSetFileOwner := (⟨some 40, 0⟩ : Zig.Ptr), dirSetPermissions := (⟨some 41, 0⟩ : Zig.Ptr), dirSetFilePermissions := (⟨some 42, 0⟩ : Zig.Ptr), dirSetTimestamps := (⟨some 43, 0⟩ : Zig.Ptr), dirHardLink := (⟨some 44, 0⟩ : Zig.Ptr), fileStat := (⟨some 45, 0⟩ : Zig.Ptr), fileLength := (⟨some 46, 0⟩ : Zig.Ptr), fileClose := (⟨some 47, 0⟩ : Zig.Ptr), fileWritePositional := (⟨some 48, 0⟩ : Zig.Ptr), fileWriteFileStreaming := (⟨some 49, 0⟩ : Zig.Ptr), fileWriteFilePositional := (⟨some 50, 0⟩ : Zig.Ptr), fileReadPositional := (⟨some 51, 0⟩ : Zig.Ptr), fileSeekBy := (⟨some 52, 0⟩ : Zig.Ptr), fileSeekTo := (⟨some 53, 0⟩ : Zig.Ptr), fileSync := (⟨some 54, 0⟩ : Zig.Ptr), fileIsTty := (⟨some 55, 0⟩ : Zig.Ptr), fileEnableAnsiEscapeCodes := (⟨some 56, 0⟩ : Zig.Ptr), fileSupportsAnsiEscapeCodes := (⟨some 57, 0⟩ : Zig.Ptr), fileSetLength := (⟨some 58, 0⟩ : Zig.Ptr), fileSetOwner := (⟨some 59, 0⟩ : Zig.Ptr), fileSetPermissions := (⟨some 60, 0⟩ : Zig.Ptr), fileSetTimestamps := (⟨some 61, 0⟩ : Zig.Ptr), fileLock := (⟨some 62, 0⟩ : Zig.Ptr), fileTryLock := (⟨some 63, 0⟩ : Zig.Ptr), fileUnlock := (⟨some 64, 0⟩ : Zig.Ptr), fileDowngradeLock := (⟨some 65, 0⟩ : Zig.Ptr), fileRealPath := (⟨some 66, 0⟩ : Zig.Ptr), fileHardLink := (⟨some 67, 0⟩ : Zig.Ptr), fileMemoryMapCreate := (⟨some 68, 0⟩ : Zig.Ptr), fileMemoryMapDestroy := (⟨some 69, 0⟩ : Zig.Ptr), fileMemoryMapSetLength := (⟨some 70, 0⟩ : Zig.Ptr), fileMemoryMapRead := (⟨some 71, 0⟩ : Zig.Ptr), fileMemoryMapWrite := (⟨some 72, 0⟩ : Zig.Ptr), processExecutableOpen := (⟨some 73, 0⟩ : Zig.Ptr), processExecutablePath := (⟨some 74, 0⟩ : Zig.Ptr), lockStderr := (⟨some 75, 0⟩ : Zig.Ptr), tryLockStderr := (⟨some 76, 0⟩ : Zig.Ptr), unlockStderr := (⟨some 77, 0⟩ : Zig.Ptr), processCurrentPath := (⟨some 78, 0⟩ : Zig.Ptr), processSetCurrentDir := (⟨some 79, 0⟩ : Zig.Ptr), processSetCurrentPath := (⟨some 80, 0⟩ : Zig.Ptr), processReplace := (⟨some 81, 0⟩ : Zig.Ptr), processSpawn := (⟨some 82, 0⟩ : Zig.Ptr), childWait := (⟨some 83, 0⟩ : Zig.Ptr), childKill := (⟨some 84, 0⟩ : Zig.Ptr), progressParentFile := (⟨some 85, 0⟩ : Zig.Ptr), inheritParentDir := (⟨some 86, 0⟩ : Zig.Ptr), inheritParentFile := (⟨some 87, 0⟩ : Zig.Ptr), now := (⟨some 88, 0⟩ : Zig.Ptr), clockResolution := (⟨some 89, 0⟩ : Zig.Ptr), sleep := (⟨some 90, 0⟩ : Zig.Ptr), random := (⟨some 91, 0⟩ : Zig.Ptr), randomSecure := (⟨some 92, 0⟩ : Zig.Ptr), netListenIp := (⟨some 93, 0⟩ : Zig.Ptr), netAccept := (⟨some 94, 0⟩ : Zig.Ptr), netBindIp := (⟨some 95, 0⟩ : Zig.Ptr), netConnectIp := (⟨some 96, 0⟩ : Zig.Ptr), netListenUnix := (⟨some 97, 0⟩ : Zig.Ptr), netConnectUnix := (⟨some 98, 0⟩ : Zig.Ptr), netSocketCreatePair := (⟨some 99, 0⟩ : Zig.Ptr), netWriteFile := (⟨some 100, 0⟩ : Zig.Ptr), netClose := (⟨some 101, 0⟩ : Zig.Ptr), netShutdown := (⟨some 102, 0⟩ : Zig.Ptr), netInterfaceNameResolve := (⟨some 103, 0⟩ : Zig.Ptr), netInterfaceName := (⟨some 104, 0⟩ : Zig.Ptr), netLookup := (⟨some 105, 0⟩ : Zig.Ptr) } : Io_VTable) : Io_VTable), 8, .constGlobal)]

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

/-- The spawn targets of the program; fields are captured by value. -/
inductive Tgt where
  | lap (a : (Io) × (Io_Clock_Timestamp) × (Zig.Ptr))

/-- The child protocol obligation for the complete captured tuple. Pointer
identities are copied; a proof must explicitly justify ownership transfer or sharing. -/
abbrev Tgt.spawnInit {γ : Type} (P : Zig.Conc.Proto Tgt γ) (target : Tgt) (ghost : γ) : Prop :=
  P.init target ghost

/-- Each captured field in source order. A value is copied and carries no ownership;
a pointer or slice copies only its identity, so a spawn proof must hand over or share its
region (`Zig.FCapture.grant`). An `other` field's obligation cannot be discharged. -/
def Tgt.captures : Tgt → List Zig.Conc.Capture
  | .lap (_, _, capture2) => [.other, .value, .ptr capture2]

/-- The environment's implementations of the open interfaces (`docs/interfaces.md`,
premise EXT-05): `call<i> f args` runs the environment's function at `f`, a pointer that is no
function of the program. -/
class Ext where
  /-- `fn (?*anyopaque, Io.Clock) Io.Timestamp` -/
  call0 : Zig.Ptr → (Option (Zig.Ptr)) → (Io_Clock) → Zig.ConcM Tgt (Io_Timestamp)

/-- The closed program's environment: no function besides the program's. -/
@[reducible] def Ext.closed : Ext where
  call0 _ _ _ := throw .illegal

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

def Io_Threaded_nowPosix [Ext] [Zig.Os.HasEnv] (p0 : Io_Clock) : Zig.ConcM Tgt (Io_Timestamp) := do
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

def Io_Threaded_now [Ext] [Zig.Os.HasEnv] (p0 : Option (Zig.Ptr)) (p1 : Io_Clock) : Zig.ConcM Tgt (Io_Timestamp) := do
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

structure wallNowLocals where
  deriving Inhabited

inductive wallNowExit where
  | ret (v : Io_Timestamp)

def wallNow [Ext] [Zig.Os.HasEnv] (p0 : Option (Zig.Ptr)) (p1 : Io_Clock) : Zig.ConcM Tgt (Io_Timestamp) := do
  let e ← ((do
    let i2 ← Zig.callC (Io_Threaded_now p0 Io_Clock.real)
    pure (.ret i2)) : Zig.CM Tgt wallNowLocals wallNowExit).run' (default : wallNowLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] wallNow

structure Io_Clock_Timestamp_nowLocals where
  local2 : Io_Clock_Timestamp
  deriving Inhabited

inductive Io_Clock_Timestamp_nowExit where
  | ret (v : Io_Clock_Timestamp)

def Io_Clock_Timestamp_now [Ext] [Zig.Os.HasEnv] (p0 : Io) (p1 : Io_Clock) : Zig.ConcM Tgt (Io_Clock_Timestamp) := do
  let e ← ((do
    let i4 ← pure ((p0).vtable)
    let i5 ← Zig.callMC (Zig.ptrProject i4 (·.add 704))
    let i6 ← Zig.load (Zig.Ptr) 8 i5
    let i7 ← pure ((p0).userdata)
    let i8 ← (if i6 == (⟨some 88, 0⟩ : Zig.Ptr) then Zig.callC (Io_Threaded_now i7 p1) else if i6 == (⟨some 195, 0⟩ : Zig.Ptr) then Zig.callC (wallNow i7 p1) else Zig.callC (Zig.extCall (Ext.call0 i6 i7 p1)))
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

def Io_Clock_Timestamp_untilNow [Ext] [Zig.Os.HasEnv] (p0 : Io_Clock_Timestamp) (p1 : Io) : Zig.ConcM Tgt (Io_Clock_Duration) := do
  let e ← ((do
    let i2 ← pure ((p0).clock)
    let i3 ← Zig.callC (Io_Clock_Timestamp_now p1 i2)
    let i4 ← Zig.callRC (Io_Clock_Timestamp_durationTo p0 i3)
    pure (.ret i4)) : Zig.CM Tgt Io_Clock_Timestamp_untilNowLocals Io_Clock_Timestamp_untilNowExit).run' (default : Io_Clock_Timestamp_untilNowLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Io_Clock_Timestamp_untilNow

structure Io_Clock_nowLocals where
  deriving Inhabited

inductive Io_Clock_nowExit where
  | ret (v : Io_Timestamp)

def Io_Clock_now [Ext] [Zig.Os.HasEnv] (p0 : Io_Clock) (p1 : Io) : Zig.ConcM Tgt (Io_Timestamp) := do
  let e ← ((do
    let i2 ← pure ((p1).vtable)
    let i3 ← Zig.callMC (Zig.ptrProject i2 (·.add 704))
    let i4 ← Zig.load (Zig.Ptr) 8 i3
    let i5 ← pure ((p1).userdata)
    let i6 ← (if i4 == (⟨some 88, 0⟩ : Zig.Ptr) then Zig.callC (Io_Threaded_now i5 p0) else if i4 == (⟨some 195, 0⟩ : Zig.Ptr) then Zig.callC (wallNow i5 p0) else Zig.callC (Zig.extCall (Ext.call0 i4 i5 p0)))
    pure (.ret i6)) : Zig.CM Tgt Io_Clock_nowLocals Io_Clock_nowExit).run' (default : Io_Clock_nowLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Io_Clock_now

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
    let _i7 ← modify (fun s => { s with local1 := { s.local1 with vtable := (⟨some 213, 0⟩ : Zig.Ptr) } })
    pure (.ret (← get).local1)) : Zig.MM Io_Threaded_ioLocals Io_Threaded_ioExit).run' (default : Io_Threaded_ioLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Io_Threaded_io

structure Io_Timestamp_untilNowLocals where
  deriving Inhabited

inductive Io_Timestamp_untilNowExit where
  | ret (v : Io_Duration)

def Io_Timestamp_untilNow [Ext] [Zig.Os.HasEnv] (p0 : Io_Timestamp) (p1 : Io) (p2 : Io_Clock) : Zig.ConcM Tgt (Io_Duration) := do
  let e ← ((do
    let i3 ← Zig.callC (Io_Clock_now p2 p1)
    let i4 ← Zig.callRC (Io_Timestamp_durationTo p0 i3)
    pure (.ret i4)) : Zig.CM Tgt Io_Timestamp_untilNowLocals Io_Timestamp_untilNowExit).run' (default : Io_Timestamp_untilNowLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] Io_Timestamp_untilNow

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

structure elapsedLocals where
  deriving Inhabited

inductive elapsedExit where
  | ret (v : Io_Clock_Duration)

def elapsed [Ext] [Zig.Os.HasEnv] (p0 : Io) (p1 : Io_Clock) : Zig.ConcM Tgt (Io_Clock_Duration) := do
  let e ← ((do
    let i2 ← Zig.callC (Io_Clock_Timestamp_now p0 p1)
    let i3 ← Zig.callC (Io_Clock_Timestamp_untilNow i2 p0)
    pure (.ret i3)) : Zig.CM Tgt elapsedLocals elapsedExit).run' (default : elapsedLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] elapsed

structure elapsedRawLocals where
  deriving Inhabited

inductive elapsedRawExit where
  | ret (v : Io_Duration)

def elapsedRaw [Ext] [Zig.Os.HasEnv] (p0 : Io) (p1 : Io_Clock) : Zig.ConcM Tgt (Io_Duration) := do
  let e ← ((do
    let i2 ← Zig.callC (Io_Clock_now p1 p0)
    let i3 ← Zig.callC (Io_Timestamp_untilNow i2 p0 p1)
    pure (.ret i3)) : Zig.CM Tgt elapsedRawLocals elapsedRawExit).run' (default : elapsedRawLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] elapsedRaw

structure elapsedThreadedLocals where
  deriving Inhabited

inductive elapsedThreadedExit where
  | ret (v : Io_Clock_Duration)

def elapsedThreaded [Ext] [Zig.Os.HasEnv] (p0 : Zig.Ptr) (p1 : Io_Clock) : Zig.ConcM Tgt (Io_Clock_Duration) := do
  let e ← ((do
    let i2 ← Zig.callMC (Io_Threaded_io p0)
    let i3 ← Zig.callC (elapsed i2 p1)
    pure (.ret i3)) : Zig.CM Tgt elapsedThreadedLocals elapsedThreadedExit).run' (default : elapsedThreadedLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] elapsedThreaded

structure elapsedWallLocals where
  deriving Inhabited

inductive elapsedWallExit where
  | ret (v : Io_Clock_Duration)

def elapsedWall [Ext] [Zig.Os.HasEnv] (p0 : Zig.Ptr) (p1 : Io_Clock) : Zig.ConcM Tgt (Io_Clock_Duration) := do
  let e ← ((do
    let i2 ← pure (p0)
    let i3 ← pure (some i2)
    let i4 ← pure { userdata := i3, vtable := (⟨some 106, 0⟩ : Zig.Ptr) : Io }
    let i5 ← Zig.callC (elapsed i4 p1)
    pure (.ret i5)) : Zig.CM Tgt elapsedWallLocals elapsedWallExit).run' (default : elapsedWallLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] elapsedWall

structure lapLocals where
  deriving Inhabited

inductive lapExit where
  | ret

def lap [Ext] [Zig.Os.HasEnv] (p0 : Io) (p1 : Io_Clock_Timestamp) (p2 : Zig.Ptr) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let i3 ← Zig.callC (Io_Clock_Timestamp_untilNow p1 p0)
    let i4 ← pure ((i3).raw)
    let _i5 ← Zig.store (α := Io_Duration) 16 p2 i4
    pure .ret) : Zig.CM Tgt lapLocals lapExit).run' (default : lapLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] lap

structure lapsLocals where
  a : Zig.Ptr
  b : Zig.Ptr
  local29 : Zig.Ptr
  deriving Inhabited

inductive lapsExit where
  | ret (v : Except Zig.ErrName (Laps))
  | br14 (v : Zig.ThreadId)

def laps [Ext] [Zig.Os.HasEnv] (p0 : Io) (p1 : Io_Clock) : Zig.ConcM Tgt (Except Zig.ErrName (Laps)) := do
  let s3 ← Zig.allocStack 16 16
  let s5 ← Zig.allocStack 16 16
  let s29 ← Zig.allocStack 64 16
  let e ← ((do
    let i2 ← Zig.callC (Io_Clock_Timestamp_now p0 p1)
    let i3 ← pure (← get).a
    let _i4 ← Zig.storeUndef (Io_Duration) 16 i3
    let i5 ← pure (← get).b
    let _i6 ← Zig.storeUndef (Io_Duration) 16 i5
    let i7 ← pure (p0, i2, i3)
    let i8 ← Zig.spawnC (Tgt.lap i7)
    match i8 with
    | .error _ => (do
      let i10 ← Zig.callRC (Zig.unwrapErr i8)
      let i11 ← pure (i10)
      let i12 ← pure ((.error i11) : Except Zig.ErrName (Laps))
      pure (.ret i12))
    | .ok v9 => (do
      match ← ((do
        let i15 ← pure (p0, i2, i5)
        let i16 ← Zig.spawnC (Tgt.lap i15)
        let i17 ← pure (Zig.isNonErr i16)
        if i17 then (do
          let i19 ← Zig.callRC (Zig.unwrapPayload i16)
          pure (.br14 i19))
        else (do
          let _i21 ← Zig.callRC (Zig.unwrapErr i16)
          let i22 ← Zig.callRC (Zig.unwrapErr i16)
          let _i23 ← Zig.joinC v9
          let i24 ← pure (i22)
          let i25 ← pure ((.error i24) : Except Zig.ErrName (Laps))
          pure (.ret i25))) : Zig.CM Tgt lapsLocals lapsExit) with
      | .br14 v14 => (do
        let _i27 ← Zig.joinC v9
        let _i28 ← Zig.joinC v14
        let i29 ← pure (← get).local29
        let i30 ← Zig.errSetOk (Laps) 16 i29
        let i31 ← pure i30
        let i32 ← Zig.load (Io_Duration) 16 i3
        let _i33 ← Zig.store (α := Io_Duration) 16 i31 i32
        let i34 ← Zig.callMC (Zig.ptrProject i30 (·.add 16))
        let i35 ← Zig.load (Io_Duration) 16 i5
        let _i36 ← Zig.store (α := Io_Duration) 16 i34 i35
        let i37 ← Zig.callMC (Zig.ptrProject i30 (·.add 32))
        let i38 ← Zig.callC (Io_Clock_Timestamp_untilNow i2 p0)
        let i39 ← pure ((i38).raw)
        let _i40 ← Zig.store (α := Io_Duration) 16 i37 i39
        pure (.ret (← (letI : Zig.Enc (Except Zig.ErrName (Laps)) := Zig.errorUnionEnc (⟨#["LockedMemoryLimitExceeded", "OutOfMemory", "SystemResources", "ThreadQuotaExceeded", "Unexpected"], by decide, by decide⟩ : Zig.ErrorDomain) ((inferInstance : Zig.Enc (Laps))); Zig.load (Except Zig.ErrName (Laps)) 16 i29))))
      | e => pure e)) : Zig.CM Tgt lapsLocals lapsExit).run' { (default : lapsLocals) with a := s3, b := s5, local29 := s29 }
  Zig.free s29
  Zig.free s5
  Zig.free s3
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] laps

structure lapsThreadedLocals where
  deriving Inhabited

inductive lapsThreadedExit where
  | ret (v : Except Zig.ErrName (Laps))

def lapsThreaded [Ext] [Zig.Os.HasEnv] (p0 : Zig.Ptr) (p1 : Io_Clock) : Zig.ConcM Tgt (Except Zig.ErrName (Laps)) := do
  let e ← ((do
    let i2 ← Zig.callMC (Io_Threaded_io p0)
    let i3 ← Zig.callC (laps i2 p1)
    let i4 ← pure (i3)
    pure (.ret i4)) : Zig.CM Tgt lapsThreadedLocals lapsThreadedExit).run' (default : lapsThreadedLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] lapsThreaded

/-- Runs a spawn target (`Zig.Sched.run`). -/
def dispatch [Ext] [Zig.Os.HasEnv] : Tgt → Zig.ConcM Tgt Unit
  | .lap a =>
    let (capture0, capture1, capture2) := a
    discard (lap capture0 capture1 capture2)

attribute [zig_run] dispatch

end IoClock.V0_17_1