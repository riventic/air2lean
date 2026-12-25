-- air2lean-profile: {"allocator_model":"std","correspondence":"model","float_semantics":"ieee","profile":{"abi":"musl","backend":"stage2_llvm","build_mode":"ReleaseSafe","cpu":"arch8","endian":"big","error_layout":"type-table","error_set_bits":16,"error_tracing":false,"export_stage":"analyzed-air","features":[],"float_mode":"per-instruction","name":"abi64-be-v1","pointer_bits":64,"schema":12,"target_triple":"s390x-linux.5.10...6.16-musl","zig_version":"0.15.2"}}
import ZigLean


namespace BigEndian.Conc.V0_15_2.S390x

open scoped Zig.BigEndian

structure os_linux_timespec__struct_1 where
  sec : BitVec 64
  nsec : BitVec 64
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc os_linux_timespec__struct_1 :=
  Zig.Enc.record 16 8 (fun (v : os_linux_timespec__struct_1) => (v.sec, v.nsec)) (fun t => ({ sec := t.1, nsec := t.2 } : os_linux_timespec__struct_1)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 64)) (Zig.Enc.Parts.last 8 (inferInstance : Zig.Enc (BitVec 64))))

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

structure Pair where
  lo : BitVec 12
  hi : BitVec 20
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Packed Pair 32 where
  toBits v := ((Zig.Packed.toBits v.lo).setWidth 32 <<< 0) ||| ((Zig.Packed.toBits v.hi).setWidth 32 <<< 12)
  ofBits b := { lo := Zig.Packed.get b 0, hi := Zig.Packed.get b 12 }

instance : Zig.Enc Pair where
  size := 4
  align := 4
  encode v := Zig.Enc.encode (Zig.Packed.toBits v)
  decode bs := do
    let b : BitVec 32 ← Zig.Enc.decode bs
    Zig.Packed.ofBits? b

structure Mode where
  bits : BitVec 16
  deriving Repr, Inhabited, DecidableEq

def Mode.off : Mode := ⟨(258 : BitVec 16)⟩
def Mode.on : Mode := ⟨(772 : BitVec 16)⟩

def Mode.toBits (e : Mode) : BitVec 16 := e.bits

def Mode.ofInt? (v : Int) : Option Mode :=
  if 0 ≤ v ∧ v ≤ 65535 then Option.some ⟨BitVec.ofInt 16 v⟩ else Option.none

def Mode.tags : Zig.TagTree Mode :=
  (.node (.node .nil 258 .off .nil) 772 .on .nil)

def Mode.isNamed (e : Mode) : Bool :=
  (Zig.TagTree.find? Mode.tags (Zig.val false e.bits)).isSome

instance : Zig.Packed Mode 16 where
  toBits := Mode.toBits
  ofBits b := ⟨b⟩

instance : Zig.Enc Mode where
  size := 2
  align := 2
  encode v := Zig.Enc.encode v.toBits
  decode bs := do
    let b : BitVec 16 ← Zig.Enc.decode bs
    pure ⟨b⟩

structure atomic_Value_u32 where
  raw : BitVec 32
  deriving Repr, Inhabited, DecidableEq

instance : Zig.Enc atomic_Value_u32 :=
  Zig.Enc.record 4 4 (fun (v : atomic_Value_u32) => (v.raw)) (fun t => ({ raw := t } : atomic_Value_u32)) (Zig.Enc.Parts.last 0 (inferInstance : Zig.Enc (BitVec 32)))

structure Thread_SpawnConfig where
  stack_size : BitVec 64
  allocator : Option (Zig.Allocator)
  deriving Repr, Inhabited, DecidableEq

/-- The program's globals at start, in block order (block `k` is global `k`): initial bytes, alignment and kind, as `mem0` places them (`Zig.Mem.ofGlobals`). -/
@[simp] abbrev globals0 : List (Array Zig.Byte × Nat × Zig.BlockKind) := [
  -- 0: concurrency.w32
  (Zig.Enc.encode ((0 : BitVec 32) : BitVec 32), 4, .global),
  -- 1: concurrency.w64
  (Zig.Enc.encode ((0 : BitVec 64) : BitVec 64), 8, .global),
  -- 2: concurrency.w16
  (Zig.Enc.encode ((0 : BitVec 16) : BitVec 16), 2, .global),
  -- 3: concurrency.wi
  (Zig.Enc.encode ((0 : BitVec 32) : BitVec 32), 4, .global),
  -- 4: concurrency.wb
  ((letI : Zig.Enc (Bool) := Zig.boolEncLoose; Zig.Enc.encode (false : Bool)), 1, .global),
  -- 5: concurrency.we
  (Zig.Enc.encode (Mode.off : Mode), 2, .global),
  -- 6: concurrency.wp
  (Zig.Enc.encode (({ lo := (0 : BitVec 12), hi := (0 : BitVec 20) } : Pair) : Pair), 4, .global),
  -- 7: concurrency.wq
  (Zig.Enc.encode ((⟨some 0, 0⟩ : Zig.Ptr) : Zig.Ptr), 8, .global),
  -- 8: concurrency.wo
  (Zig.Enc.encode (none : Option (Zig.Ptr)), 8, .global),
  -- 9: concurrency.w8
  (Zig.Enc.encode ((0 : BitVec 8) : BitVec 8), 1, .global),
  -- 10: concurrency.w24
  (Zig.Enc.encode ((0 : BitVec 24) : BitVec 24), 4, .global)]

/-- The memory at program start under the placement `σ`: block `k` is global `k`. -/
def mem0 (σ : Zig.Placement) : Zig.Mem := Zig.Mem.ofGlobals σ globals0

/-- The spawn targets of the program; fields are captured by value. -/
inductive Tgt where
  | adder (a : (Zig.Ptr) × (BitVec 32))
  | writer (a : (Zig.Ptr) × (BitVec 32))

/-- The child protocol obligation for the complete captured tuple. Pointer
identities are copied; a proof must explicitly justify ownership transfer or sharing. -/
abbrev Tgt.spawnInit {γ : Type} (P : Zig.Conc.Proto Tgt γ) (target : Tgt) (ghost : γ) : Prop :=
  P.init target ghost

/-- Each captured field in source order. A value is copied and carries no ownership;
a pointer or slice copies only its identity, so a spawn proof must hand over or share its
region (`Zig.FCapture.grant`). An `other` field's obligation cannot be discharged. -/
def Tgt.captures : Tgt → List Zig.Conc.Capture
  | .adder (capture0, _) => [.ptr capture0, .value]
  | .writer (capture0, _) => [.ptr capture0, .value]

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
        let i27 ← Zig.callC (Zig.Os.Linux.futex_4arg i20 (Zig.Packed.toBits ({ cmd := os_linux_FUTEX_COMMAND.WAIT, «private» := true, realtime := false, _reserved := (0 : BitVec 23) } : os_linux_FUTEX_OP)) p1 v21 (abi := { order := .big, errnos := .generic, kernelHigh := false }))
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
            let i9 ← Zig.atomicLoadCOf .big (n := 32) Zig.AtomicOrder.seqCst 4 i8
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

structure atomic_Value_u32_initLocals where
  local1 : atomic_Value_u32
  deriving Inhabited

inductive atomic_Value_u32_initExit where
  | ret (v : atomic_Value_u32)

def atomic_Value_u32_init (p0 : BitVec 32) : Zig.Result (atomic_Value_u32) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with local1 := { s.local1 with raw := p0 } })
    pure (.ret (← get).local1)) : Zig.M atomic_Value_u32_initLocals atomic_Value_u32_initExit).run' (default : atomic_Value_u32_initLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] atomic_Value_u32_init

structure adderLocals where
  i : BitVec 32
  deriving Inhabited

inductive adderExit where
  | ret
  | br6
  | br4
  | rep5

def adder.again5 : adderExit → Bool
  | .rep5 => true
  | _ => false

def adder.loop5 (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.CM Tgt adderLocals adderExit := do
  Zig.callMC Zig.tick
  match ← ((do
    let i7 ← pure ((← get).i)
    let i8 ← pure (Zig.lt false i7 p1)
    if i8 then (do
      let _i10 ← Zig.atomicRmwCOf .big Zig.RmwOp.add false Zig.AtomicOrder.seqCst 4 p0 (257 : BitVec 32)
      let i11 ← pure ((← get).i)
      let i12 ← Zig.add false i11 (1 : BitVec 32)
      let _i13 ← modify (fun s => { s with i := i12 })
      pure .br6)
    else (do
      pure .br4)) : Zig.CM Tgt adderLocals adderExit) with
  | .br6 => (do
    pure .rep5)
  | e => pure e

def adder (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let _i3 ← modify (fun s => { s with i := (0 : BitVec 32) })
    match ← ((do
      Zig.loop (adder.loop5 p0 p1) adder.again5) : Zig.CM Tgt adderLocals adderExit) with
    | .br4 => (do
      pure .ret)
    | e => pure e) : Zig.CM Tgt adderLocals adderExit).run' (default : adderLocals)
  match e with
  | .ret => pure ()
  | _ => throw .panic

attribute [zig_run] adder.loop5 adder

structure bytesThenLoadLocals where
  deriving Inhabited

inductive bytesThenLoadExit where
  | ret (v : BitVec 32)

def bytesThenLoad (p0 : BitVec 8) (p1 : BitVec 8) (p2 : BitVec 8) (p3 : BitVec 8) : Zig.ConcM Tgt (BitVec 32) := do
  let e ← ((do
    let _i4 ← Zig.store (α := BitVec 8) 1 (⟨some 0, 0⟩ : Zig.Ptr) p0
    let _i5 ← Zig.store (α := BitVec 8) 1 (⟨some 0, 1⟩ : Zig.Ptr) p1
    let _i6 ← Zig.store (α := BitVec 8) 1 (⟨some 0, 2⟩ : Zig.Ptr) p2
    let _i7 ← Zig.store (α := BitVec 8) 1 (⟨some 0, 3⟩ : Zig.Ptr) p3
    let i8 ← Zig.atomicLoadCOf .big (n := 32) Zig.AtomicOrder.seqCst 4 (⟨some 0, 0⟩ : Zig.Ptr)
    pure (.ret i8)) : Zig.CM Tgt bytesThenLoadLocals bytesThenLoadExit).run' (default : bytesThenLoadLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] bytesThenLoad

structure casSwapLocals where
  deriving Inhabited

inductive casSwapExit where
  | ret (v : BitVec 64)
  | br4 (v : BitVec 64)

def casSwap (p0 : BitVec 64) (p1 : BitVec 64) : Zig.ConcM Tgt (BitVec 64) := do
  let e ← ((do
    let _i2 ← Zig.store (α := BitVec 64) 8 (⟨some 1, 0⟩ : Zig.Ptr) p0
    let i3 ← Zig.cmpxchgCOf .big Zig.AtomicOrder.seqCst Zig.AtomicOrder.seqCst 8 (⟨some 1, 0⟩ : Zig.Ptr) p0 p1
    match ← ((do
      let i5 ← pure ((i3).isNone)
      if i5 then (do
        let i7 ← Zig.load (BitVec 64) 8 (⟨some 1, 0⟩ : Zig.Ptr)
        pure (.br4 i7))
      else (do
        pure (.br4 (0 : BitVec 64)))) : Zig.CM Tgt casSwapLocals casSwapExit) with
    | .br4 v4 => (do
      pure (.ret v4))
    | e => pure e) : Zig.CM Tgt casSwapLocals casSwapExit).run' (default : casSwapLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] casSwap

structure futexNoSleepLocals where
  word : Zig.Ptr
  deriving Inhabited

inductive futexNoSleepExit where
  | ret (v : BitVec 32)
  | br6 (v : BitVec 32)

def futexNoSleep  : Zig.ConcM Tgt (BitVec 32) := do
  let s0 ← Zig.allocStack 4 4
  let e ← ((do
    let i0 ← pure (← get).word
    let i1 ← Zig.callRC (atomic_Value_u32_init (16909060 : BitVec 32))
    let _i2 ← Zig.store (α := atomic_Value_u32) 4 i0 i1
    let i3 ← pure (i0)
    let _i4 ← Zig.callC (Thread_Futex_wait i3 (67305985 : BitVec 32))
    let i5 ← pure (i0)
    match ← ((do
      let i7 ← pure i5
      let i8 ← Zig.atomicLoadCOf .big (n := 32) Zig.AtomicOrder.relaxed 4 i7
      pure (.br6 i8)) : Zig.CM Tgt futexNoSleepLocals futexNoSleepExit) with
    | .br6 v6 => (do
      pure (.ret v6))
    | e => pure e) : Zig.CM Tgt futexNoSleepLocals futexNoSleepExit).run' { (default : futexNoSleepLocals) with word := s0 }
  Zig.free s0
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] futexNoSleep

structure futexTimedOutLocals where
  word : Zig.Ptr
  local3 : BitVec 64
  deriving Inhabited

inductive futexTimedOutExit where
  | ret (v : BitVec 32)
  | br12
  | br20 (v : BitVec 32)
  | br8
  | br5
  | rep6

def futexTimedOut.again6 : futexTimedOutExit → Bool
  | .rep6 => true
  | _ => false

def futexTimedOut.loop6 (i0 : Zig.Ptr) : Zig.CM Tgt futexTimedOutLocals futexTimedOutExit := do
  Zig.callMC Zig.tick
  let i7 ← pure ((← get).local3)
  match ← ((do
    let i9 ← pure (i7)
    let i10 ← pure (Zig.lt false i9 (64 : BitVec 64))
    if i10 then (do
      match ← ((do
        let i13 ← pure (i0)
        let i14 ← Zig.callC (Thread_Futex_timedWait i13 (16909060 : BitVec 32) (1 : BitVec 64))
        let i15 ← pure (Zig.isNonErr i14)
        if i15 then (do
          pure .br12)
        else (do
          let _i18 ← Zig.callRC (Zig.unwrapErr i14)
          let i19 ← pure (i0)
          match ← ((do
            let i21 ← pure i19
            let i22 ← Zig.atomicLoadCOf .big (n := 32) Zig.AtomicOrder.relaxed 4 i21
            pure (.br20 i22)) : Zig.CM Tgt futexTimedOutLocals futexTimedOutExit) with
          | .br20 v20 => (do
            pure (.ret v20))
          | e => pure e)) : Zig.CM Tgt futexTimedOutLocals futexTimedOutExit) with
      | .br12 => (do
        pure .br8)
      | e => pure e)
    else (do
      pure .br5)) : Zig.CM Tgt futexTimedOutLocals futexTimedOutExit) with
  | .br8 => (do
    let i27 ← Zig.add false i7 (1 : BitVec 64) (safe := false)
    let _i28 ← modify (fun s => { s with local3 := i27 })
    pure .rep6)
  | e => pure e

def futexTimedOut  : Zig.ConcM Tgt (BitVec 32) := do
  let s0 ← Zig.allocStack 4 4
  let e ← ((do
    let i0 ← pure (← get).word
    let i1 ← Zig.callRC (atomic_Value_u32_init (16909060 : BitVec 32))
    let _i2 ← Zig.store (α := atomic_Value_u32) 4 i0 i1
    let _i4 ← modify (fun s => { s with local3 := (0 : BitVec 64) })
    match ← ((do
      Zig.loop (futexTimedOut.loop6 i0) futexTimedOut.again6) : Zig.CM Tgt futexTimedOutLocals futexTimedOutExit) with
    | .br5 => (do
      pure (.ret (0 : BitVec 32)))
    | e => pure e) : Zig.CM Tgt futexTimedOutLocals futexTimedOutExit).run' { (default : futexTimedOutLocals) with word := s0 }
  Zig.free s0
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] futexTimedOut.loop6 futexTimedOut

structure heapWordLocals where
  deriving Inhabited

inductive heapWordExit where
  | ret (v : Except Zig.ErrName (BitVec 32))

-- air2lean-premises: {"ALC-09":[0]}
def heapWord (p0 : Zig.Allocator) (p1 : BitVec 32) : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 32)) := do
  let e ← ((do
    let i2 ← Zig.callSharedC (Zig.Allocator.create p0 4 4)
    match i2 with
    | .error _ => (do
      let i4 ← Zig.callRC (Zig.unwrapErr i2)
      let i5 ← pure (i4)
      let i6 ← pure ((.error i5) : Except Zig.ErrName (BitVec 32))
      pure (.ret i6))
    | .ok v3 => (do
      let _i8 ← Zig.atomicStoreCOf .big Zig.AtomicOrder.seqCst 4 v3 p1
      let i9 ← pure (v3)
      let i10 ← Zig.callMC (Zig.load (BitVec 8) 1 (i9.elem 1 (0 : BitVec 64)))
      let i11 ← Zig.intCast false false 32 i10 (safe := false)
      let i12 ← pure (Zig.shl i11 (24 : BitVec 5))
      let i13 ← Zig.callMC (Zig.load (BitVec 8) 1 (i9.elem 1 (3 : BitVec 64)))
      let i14 ← Zig.intCast false false 32 i13 (safe := false)
      let i15 ← pure (i12 ||| i14)
      let _i16 ← Zig.callSharedC (Zig.Allocator.destroy p0 4 v3)
      let i17 ← pure ((.ok i15) : Except Zig.ErrName (BitVec 32))
      pure (.ret i17))) : Zig.CM Tgt heapWordLocals heapWordExit).run' (default : heapWordLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] heapWord

structure paddedCellsLocals where
  deriving Inhabited

inductive paddedCellsExit where
  | ret (v : BitVec 32)

def paddedCells (p0 : BitVec 32) : Zig.ConcM Tgt (BitVec 32) := do
  let e ← ((do
    let _i1 ← Zig.store (α := BitVec 32) 4 (⟨some 0, 0⟩ : Zig.Ptr) p0
    let i2 ← Zig.trunc 24 <$> Zig.atomicLoadCOf .big (n := 32) Zig.AtomicOrder.seqCst 4 (⟨some 0, 0⟩ : Zig.Ptr)
    let i3 ← pure (Zig.addWrap i2 (66051 : BitVec 24))
    let _i4 ← Zig.atomicStoreCOf .big Zig.AtomicOrder.seqCst 4 (⟨some 0, 0⟩ : Zig.Ptr) (BitVec.setWidth 32 i3)
    let i5 ← pure (p0)
    let i6 ← pure (Zig.trunc 12 i5)
    let _i7 ← Zig.atomicStoreUnorderedCOf .big 2 (⟨some 2, 0⟩ : Zig.Ptr) (BitVec.signExtend 16 i6)
    let i8 ← Zig.load (BitVec 8) 1 (⟨some 0, 1⟩ : Zig.Ptr)
    let i9 ← Zig.intCast false false 32 i8 (safe := false)
    let i10 ← pure (Zig.shl i9 (24 : BitVec 5))
    let i11 ← Zig.load (BitVec 8) 1 (⟨some 2, 0⟩ : Zig.Ptr)
    let i12 ← Zig.intCast false false 32 i11 (safe := false)
    let i13 ← pure (Zig.shl i12 (16 : BitVec 5))
    let i14 ← pure (i10 ||| i13)
    let i15 ← pure (i2 &&& (65535 : BitVec 24))
    let i16 ← Zig.intCast false false 32 i15 (safe := false)
    let i17 ← pure (i14 ||| i16)
    pure (.ret i17)) : Zig.CM Tgt paddedCellsLocals paddedCellsExit).run' (default : paddedCellsLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] paddedCells

structure rmwCarryByte0Locals where
  deriving Inhabited

inductive rmwCarryByte0Exit where
  | ret (v : BitVec 8)

def rmwCarryByte0 (p0 : BitVec 16) (p1 : BitVec 16) : Zig.ConcM Tgt (BitVec 8) := do
  let e ← ((do
    let _i2 ← Zig.store (α := BitVec 16) 2 (⟨some 2, 0⟩ : Zig.Ptr) p0
    let _i3 ← Zig.atomicRmwCOf .big Zig.RmwOp.add false Zig.AtomicOrder.seqCst 2 (⟨some 2, 0⟩ : Zig.Ptr) p1
    let i4 ← Zig.load (BitVec 8) 1 (⟨some 2, 0⟩ : Zig.Ptr)
    pure (.ret i4)) : Zig.CM Tgt rmwCarryByte0Locals rmwCarryByte0Exit).run' (default : rmwCarryByte0Locals)
  match e with
  | .ret v => pure v

attribute [zig_run] rmwCarryByte0

structure rmwMaxLocals where
  deriving Inhabited

inductive rmwMaxExit where
  | ret (v : BitVec 32)

def rmwMax (p0 : BitVec 32) (p1 : BitVec 32) : Zig.ConcM Tgt (BitVec 32) := do
  let e ← ((do
    let _i2 ← Zig.store (α := BitVec 32) 4 (⟨some 3, 0⟩ : Zig.Ptr) p0
    let _i3 ← Zig.atomicRmwCOf .big Zig.RmwOp.max true Zig.AtomicOrder.seqCst 4 (⟨some 3, 0⟩ : Zig.Ptr) p1
    let i4 ← Zig.load (BitVec 32) 4 (⟨some 3, 0⟩ : Zig.Ptr)
    pure (.ret i4)) : Zig.CM Tgt rmwMaxLocals rmwMaxExit).run' (default : rmwMaxLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] rmwMax

structure storeThenBytesLocals where
  deriving Inhabited

inductive storeThenBytesExit where
  | ret (v : BitVec 32)

def storeThenBytes (p0 : BitVec 32) : Zig.ConcM Tgt (BitVec 32) := do
  let e ← ((do
    let _i1 ← Zig.atomicStoreCOf .big Zig.AtomicOrder.seqCst 4 (⟨some 0, 0⟩ : Zig.Ptr) p0
    let i2 ← Zig.load (BitVec 8) 1 (⟨some 0, 0⟩ : Zig.Ptr)
    let i3 ← Zig.intCast false false 32 i2 (safe := false)
    let i4 ← pure (Zig.shl i3 (24 : BitVec 5))
    let i5 ← Zig.load (BitVec 8) 1 (⟨some 0, 1⟩ : Zig.Ptr)
    let i6 ← Zig.intCast false false 32 i5 (safe := false)
    let i7 ← pure (Zig.shl i6 (16 : BitVec 5))
    let i8 ← pure (i4 ||| i7)
    let i9 ← Zig.load (BitVec 8) 1 (⟨some 0, 2⟩ : Zig.Ptr)
    let i10 ← Zig.intCast false false 32 i9 (safe := false)
    let i11 ← pure (Zig.shl i10 (8 : BitVec 5))
    let i12 ← pure (i8 ||| i11)
    let i13 ← Zig.load (BitVec 8) 1 (⟨some 0, 3⟩ : Zig.Ptr)
    let i14 ← Zig.intCast false false 32 i13 (safe := false)
    let i15 ← pure (i12 ||| i14)
    pure (.ret i15)) : Zig.CM Tgt storeThenBytesLocals storeThenBytesExit).run' (default : storeThenBytesLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] storeThenBytes

structure threadsAddLocals where
  c : Zig.Ptr
  deriving Inhabited

inductive threadsAddExit where
  | ret (v : Except Zig.ErrName (BitVec 32))

def threadsAdd (p0 : BitVec 32) : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 32)) := do
  let s1 ← Zig.allocStack 4 4
  let e ← ((do
    let i1 ← pure (← get).c
    let _i2 ← Zig.store (α := BitVec 32) 4 i1 (16711680 : BitVec 32)
    let i3 ← pure (i1, p0)
    let i4 ← Zig.spawnC (Tgt.adder i3)
    match i4 with
    | .error _ => (do
      let i6 ← Zig.callRC (Zig.unwrapErr i4)
      let i7 ← pure (i6)
      let i8 ← pure ((.error i7) : Except Zig.ErrName (BitVec 32))
      pure (.ret i8))
    | .ok v5 => (do
      let i10 ← pure (i1, p0)
      let i11 ← Zig.spawnC (Tgt.adder i10)
      match i11 with
      | .error _ => (do
        let i13 ← Zig.callRC (Zig.unwrapErr i11)
        let i14 ← pure (i13)
        let i15 ← pure ((.error i14) : Except Zig.ErrName (BitVec 32))
        pure (.ret i15))
      | .ok v12 => (do
        let _i17 ← Zig.joinC v5
        let _i18 ← Zig.joinC v12
        let i19 ← pure (i1)
        let i20 ← Zig.callMC (Zig.load (BitVec 8) 1 (i19.elem 1 (0 : BitVec 64)))
        let i21 ← Zig.intCast false false 32 i20 (safe := false)
        let i22 ← pure (Zig.shl i21 (24 : BitVec 5))
        let i23 ← pure (i1)
        let i24 ← Zig.atomicLoadCOf .big (n := 32) Zig.AtomicOrder.seqCst 4 i23
        let i25 ← pure (i24 &&& (16777215 : BitVec 32))
        let i26 ← pure (i22 ||| i25)
        let i27 ← pure ((.ok i26) : Except Zig.ErrName (BitVec 32))
        pure (.ret i27)))) : Zig.CM Tgt threadsAddLocals threadsAddExit).run' { (default : threadsAddLocals) with c := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] threadsAdd

structure unorderedBoolLocals where
  deriving Inhabited

inductive unorderedBoolExit where
  | ret (v : Bool)

def unorderedBool (p0 : Bool) : Zig.ConcM Tgt (Bool) := do
  let e ← ((do
    let _i1 ← Zig.atomicStoreUnorderedAsCOf .big 1 (⟨some 4, 0⟩ : Zig.Ptr) p0
    let i2 ← Zig.atomicLoadUnorderedAsCOf .big (Bool) 1 (⟨some 4, 0⟩ : Zig.Ptr)
    pure (.ret i2)) : Zig.CM Tgt unorderedBoolLocals unorderedBoolExit).run' (default : unorderedBoolLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] unorderedBool

structure unorderedEnumLocals where
  deriving Inhabited

inductive unorderedEnumExit where
  | ret (v : BitVec 32)

def unorderedEnum (p0 : Mode) : Zig.ConcM Tgt (BitVec 32) := do
  let e ← ((do
    let _i1 ← Zig.atomicStoreUnorderedAsCOf .big 2 (⟨some 5, 0⟩ : Zig.Ptr) p0
    let i2 ← Zig.load (BitVec 8) 1 (⟨some 5, 0⟩ : Zig.Ptr)
    let i3 ← Zig.intCast false false 32 i2 (safe := false)
    let i4 ← pure (Zig.shl i3 (16 : BitVec 5))
    let i5 ← Zig.atomicLoadUnorderedAsCOf .big (Mode) 2 (⟨some 5, 0⟩ : Zig.Ptr)
    let i6 ← pure (Mode.toBits i5)
    let i7 ← Zig.intCast false false 32 i6 (safe := false)
    let i8 ← pure (i4 ||| i7)
    pure (.ret i8)) : Zig.CM Tgt unorderedEnumLocals unorderedEnumExit).run' (default : unorderedEnumLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] unorderedEnum

structure writerLocals where
  deriving Inhabited

inductive writerExit where
  | ret

def writer (p0 : Zig.Ptr) (p1 : BitVec 32) : Zig.ConcM Tgt (Unit) := do
  let e ← ((do
    let _i2 ← Zig.atomicStoreUnorderedCOf .big 4 p0 p1
    let i3 ← pure (Zig.addWrap p1 (1 : BitVec 32))
    let _i4 ← Zig.atomicStoreUnorderedCOf .big 4 p0 i3
    pure .ret) : Zig.CM Tgt writerLocals writerExit).run' (default : writerLocals)
  match e with
  | .ret => pure ()

attribute [zig_run] writer

structure unorderedJoinLocals where
  c : Zig.Ptr
  deriving Inhabited

inductive unorderedJoinExit where
  | ret (v : Except Zig.ErrName (BitVec 32))

def unorderedJoin (p0 : BitVec 32) : Zig.ConcM Tgt (Except Zig.ErrName (BitVec 32)) := do
  let s1 ← Zig.allocStack 4 4
  let e ← ((do
    let i1 ← pure (← get).c
    let _i2 ← Zig.store (α := BitVec 32) 4 i1 (0 : BitVec 32)
    let i3 ← pure (i1, p0)
    let i4 ← Zig.spawnC (Tgt.writer i3)
    match i4 with
    | .error _ => (do
      let i6 ← Zig.callRC (Zig.unwrapErr i4)
      let i7 ← pure (i6)
      let i8 ← pure ((.error i7) : Except Zig.ErrName (BitVec 32))
      pure (.ret i8))
    | .ok v5 => (do
      let _i10 ← Zig.joinC v5
      let i11 ← pure (i1)
      let i12 ← Zig.atomicLoadUnorderedCOf .big (n := 32) 4 i11
      let i13 ← pure ((.ok i12) : Except Zig.ErrName (BitVec 32))
      pure (.ret i13))) : Zig.CM Tgt unorderedJoinLocals unorderedJoinExit).run' { (default : unorderedJoinLocals) with c := s1 }
  Zig.free s1
  match e with
  | .ret v => pure v

attribute [zig_run] unorderedJoin

structure unorderedPackedLocals where
  deriving Inhabited

inductive unorderedPackedExit where
  | ret (v : BitVec 32)

def unorderedPacked (p0 : BitVec 12) (p1 : BitVec 20) : Zig.ConcM Tgt (BitVec 32) := do
  let e ← ((do
    let i2 ← pure { lo := p0, hi := p1 : Pair }
    let _i3 ← Zig.atomicStoreUnorderedAsCOf .big 4 (⟨some 6, 0⟩ : Zig.Ptr) i2
    let i4 ← Zig.atomicLoadUnorderedAsCOf .big (Pair) 4 (⟨some 6, 0⟩ : Zig.Ptr)
    let i5 ← Zig.load (BitVec 8) 1 (⟨some 6, 0⟩ : Zig.Ptr)
    let i6 ← Zig.intCast false false 32 i5 (safe := false)
    let i7 ← pure (Zig.shl i6 (24 : BitVec 5))
    let i8 ← pure ((i4).lo)
    let i9 ← pure ((i4).hi)
    let i10 ← pure (i9 &&& (4095 : BitVec 20))
    let i11 ← Zig.intCast false false 20 i8 (safe := false)
    let i12 ← pure (Zig.addWrap i11 i10)
    let i13 ← Zig.intCast false false 32 i12 (safe := false)
    let i14 ← pure (i7 ||| i13)
    pure (.ret i14)) : Zig.CM Tgt unorderedPackedLocals unorderedPackedExit).run' (default : unorderedPackedLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] unorderedPacked

structure unorderedPointersLocals where
  deriving Inhabited

inductive unorderedPointersExit where
  | ret (v : BitVec 32)
  | br4 (v : Option (Zig.Ptr))
  | br10 (v : Zig.Ptr)

def unorderedPointers (p0 : BitVec 32) (p1 : Bool) : Zig.ConcM Tgt (BitVec 32) := do
  let e ← ((do
    let _i2 ← Zig.store (α := BitVec 32) 4 (⟨some 0, 0⟩ : Zig.Ptr) p0
    let _i3 ← Zig.atomicStoreUnorderedEncC (α := Zig.Ptr) 8 (⟨some 7, 0⟩ : Zig.Ptr) (⟨some 0, 0⟩ : Zig.Ptr)
    match ← ((do
      if p1 then (do
        pure (.br4 none))
      else (do
        pure (.br4 (some (⟨some 0, 0⟩ : Zig.Ptr))))) : Zig.CM Tgt unorderedPointersLocals unorderedPointersExit) with
    | .br4 v4 => (do
      let _i8 ← Zig.atomicStoreUnorderedEncC (α := Option (Zig.Ptr)) 8 (⟨some 8, 0⟩ : Zig.Ptr) v4
      let i9 ← Zig.atomicLoadUnorderedEncC (Zig.Ptr) 8 (⟨some 7, 0⟩ : Zig.Ptr)
      match ← ((do
        let i11 ← Zig.atomicLoadUnorderedEncC (Option (Zig.Ptr)) 8 (⟨some 8, 0⟩ : Zig.Ptr)
        let i12 ← Zig.callRC (Zig.optPtrIsSome i11)
        if i12 then (do
          let i14 ← Zig.optPayload i11
          pure (.br10 i14))
        else (do
          pure (.ret (1 : BitVec 32)))) : Zig.CM Tgt unorderedPointersLocals unorderedPointersExit) with
      | .br10 v10 => (do
        let i17 ← Zig.load (BitVec 32) 4 i9
        let i18 ← pure (Zig.addWrap i17 (1 : BitVec 32))
        let _i19 ← Zig.store (α := BitVec 32) 4 i9 i18
        let i20 ← Zig.load (BitVec 32) 4 v10
        pure (.ret i20))
      | e => pure e)
    | e => pure e) : Zig.CM Tgt unorderedPointersLocals unorderedPointersExit).run' (default : unorderedPointersLocals)
  match e with
  | .ret v => pure v
  | _ => throw .panic

attribute [zig_run] unorderedPointers

structure unorderedSignedLocals where
  deriving Inhabited

inductive unorderedSignedExit where
  | ret (v : BitVec 32)

def unorderedSigned (p0 : BitVec 8) (p1 : BitVec 8) (p2 : BitVec 8) (p3 : BitVec 8) : Zig.ConcM Tgt (BitVec 32) := do
  let e ← ((do
    let _i4 ← Zig.store (α := BitVec 8) 1 (⟨some 3, 0⟩ : Zig.Ptr) p0
    let _i5 ← Zig.store (α := BitVec 8) 1 (⟨some 3, 1⟩ : Zig.Ptr) p1
    let _i6 ← Zig.store (α := BitVec 8) 1 (⟨some 3, 2⟩ : Zig.Ptr) p2
    let _i7 ← Zig.store (α := BitVec 8) 1 (⟨some 3, 3⟩ : Zig.Ptr) p3
    let i8 ← Zig.atomicLoadUnorderedCOf .big (n := 32) 4 (⟨some 3, 0⟩ : Zig.Ptr)
    pure (.ret i8)) : Zig.CM Tgt unorderedSignedLocals unorderedSignedExit).run' (default : unorderedSignedLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] unorderedSigned

structure unorderedWidthsLocals where
  deriving Inhabited

inductive unorderedWidthsExit where
  | ret (v : BitVec 64)

def unorderedWidths (p0 : BitVec 64) : Zig.ConcM Tgt (BitVec 64) := do
  let e ← ((do
    let i1 ← pure (Zig.trunc 8 p0)
    let _i2 ← Zig.atomicStoreUnorderedCOf .big 1 (⟨some 9, 0⟩ : Zig.Ptr) i1
    let i3 ← pure (Zig.trunc 16 p0)
    let _i4 ← Zig.atomicStoreUnorderedCOf .big 2 (⟨some 2, 0⟩ : Zig.Ptr) i3
    let i5 ← pure (Zig.trunc 24 p0)
    let _i6 ← Zig.atomicStoreUnorderedCOf .big 4 (⟨some 10, 0⟩ : Zig.Ptr) (BitVec.setWidth 32 i5)
    let _i7 ← Zig.atomicStoreUnorderedCOf .big 8 (⟨some 1, 0⟩ : Zig.Ptr) p0
    let i8 ← Zig.atomicLoadUnorderedCOf .big (n := 8) 1 (⟨some 9, 0⟩ : Zig.Ptr)
    let i9 ← Zig.atomicLoadUnorderedCOf .big (n := 16) 2 (⟨some 2, 0⟩ : Zig.Ptr)
    let i10 ← Zig.intCast false false 64 i9 (safe := false)
    let i11 ← Zig.intCast false false 64 i8 (safe := false)
    let i12 ← pure (Zig.addWrap i11 i10)
    let i13 ← Zig.trunc 24 <$> Zig.atomicLoadUnorderedCOf .big (n := 32) 4 (⟨some 10, 0⟩ : Zig.Ptr)
    let i14 ← Zig.intCast false false 64 i13 (safe := false)
    let i15 ← pure (Zig.addWrap i12 i14)
    let i16 ← Zig.atomicLoadUnorderedCOf .big (n := 64) 8 (⟨some 1, 0⟩ : Zig.Ptr)
    let i17 ← pure (Zig.addWrap i15 i16)
    let i18 ← Zig.load (BitVec 8) 1 (⟨some 1, 0⟩ : Zig.Ptr)
    let i19 ← Zig.intCast false false 64 i18 (safe := false)
    let i20 ← pure (Zig.shl i19 (56 : BitVec 6))
    let i21 ← pure (i20 ^^^ i17)
    pure (.ret i21)) : Zig.CM Tgt unorderedWidthsLocals unorderedWidthsExit).run' (default : unorderedWidthsLocals)
  match e with
  | .ret v => pure v

attribute [zig_run] unorderedWidths

/-- Runs a spawn target (`Zig.Sched.run`). -/
def dispatch : Tgt → Zig.ConcM Tgt Unit
  | .adder a =>
    let (capture0, capture1) := a
    discard (adder capture0 capture1)
  | .writer a =>
    let (capture0, capture1) := a
    discard (writer capture0 capture1)

attribute [zig_run] dispatch

end BigEndian.Conc.V0_15_2.S390x