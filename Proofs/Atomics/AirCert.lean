-- air2lean AIR semantics certificate (docs/air-semantics.md). Generated; do not edit.
import Air2Lean.Sem
import Air2Lean.SemLoop
import Air2Lean.SemRun
import Air2Lean.CertEquations
import Air2Lean.PolicyTable
import Air2Lean.CertCallees
import Air2Lean.CertAnswers
import Air2Lean.SemSched
import Air2Lean.SemStruct
import Air2Lean.SemTuple
import Proofs.Atomics.Gen

set_option linter.unusedSimpArgs false

noncomputable section

namespace Atomics.AirCert

open Air2Lean Air2Lean.Sem

/-! Certified: `atomic.Value(u32).init`, `atomics.mpRelAcq`, `atomics.mpRelaxed`, `atomics.mpWriter`, `atomics.mpWriterRelaxed`, `atomics.push`, `atomics.sb`, `atomics.sbRelaxed`, `atomics.stackPush`, `atomics.twoPlusTwoW`, `atomics.ww`

Outside the certificate fragment:

(none)

Spawn policy: `.available` (`--spawn-policy`). The certificates of the concurrent
functions are over it, as the generated spawns are.

The Canon rewrites that fired on each function (`Raw.canonicalizeTraced`); a certificate
is over the canonical AIR, so they are trusted (docs/air-semantics.md §Canonicalization), but not
by a theorem about an exported function (`_raw`).
A rewrite is not listed where its actual input and output are natively bound (TRU-02) to a
generic theorem (`CanonCertificate.bound`, whose theorems docs/air-semantics.md
§Canonicalization lists); that binding is per function, and the program-level renaming
stays trusted:

* `atomic.Value(u32).init` trusted-Canon: none
* `atomics.mpRelAcq` trusted-Canon: none
* `atomics.mpRelaxed` trusted-Canon: none
* `atomics.mpWriter` trusted-Canon: none
* `atomics.mpWriterRelaxed` trusted-Canon: none
* `atomics.push` trusted-Canon: none
* `atomics.sb` trusted-Canon: none
* `atomics.sbRelaxed` trusted-Canon: none
* `atomics.stackPush` trusted-Canon: none
* `atomics.twoPlusTwoW` trusted-Canon: none
* `atomics.ww` trusted-Canon: none

The rewrites below are bound only up to `≼` (`CanonCertificate.boundRel`). A run that
is neither stuck nor illegal before the rewrite has the same outcome after it. A claim
of no illegal behaviour must still treat these rewrites as trusted.

* `atomics.stackPush` ub-refined-Canon: itemReads
-/

noncomputable def shared_0 : @_root_.Air2Lean.Dialect :=
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_16_0
"aarch64"
"macos"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
@_root_.Air2Lean.Endian.little
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16)))
"stage2_llvm"
"ReleaseSafe"
@_root_.Bool.false
(@_root_.List.toArray
@_root_.String
(@_root_.List.cons
@_root_.String
"aes"
(@_root_.List.cons
@_root_.String
"aggressive_fma"
(@_root_.List.cons
@_root_.String
"alternate_sextload_cvt_f32_pattern"
(@_root_.List.cons
@_root_.String
"altnzcv"
(@_root_.List.cons
@_root_.String
"am"
(@_root_.List.cons
@_root_.String
"arith_bcc_fusion"
(@_root_.List.cons
@_root_.String
"arith_cbz_fusion"
(@_root_.List.cons
@_root_.String
"ccdp"
(@_root_.List.cons
@_root_.String
"ccidx"
(@_root_.List.cons
@_root_.String
"ccpp"
(@_root_.List.cons
@_root_.String
"complxnum"
(@_root_.List.cons
@_root_.String
"contextidr_el2"
(@_root_.List.cons
@_root_.String
"crc"
(@_root_.List.cons
@_root_.String
"disable_latency_sched_heuristic"
(@_root_.List.cons
@_root_.String
"dit"
(@_root_.List.cons
@_root_.String
"dotprod"
(@_root_.List.cons
@_root_.String
"el2vmsa"
(@_root_.List.cons
@_root_.String
"el3"
(@_root_.List.cons
@_root_.String
"flagm"
(@_root_.List.cons
@_root_.String
"fp16fml"
(@_root_.List.cons
@_root_.String
"fp_armv8"
(@_root_.List.cons
@_root_.String
"fptoint"
(@_root_.List.cons
@_root_.String
"fullfp16"
(@_root_.List.cons
@_root_.String
"fuse_address"
(@_root_.List.cons
@_root_.String
"fuse_aes"
(@_root_.List.cons
@_root_.String
"fuse_arith_logic"
(@_root_.List.cons
@_root_.String
"fuse_crypto_eor"
(@_root_.List.cons
@_root_.String
"fuse_csel"
(@_root_.List.cons
@_root_.String
"fuse_literals"
(@_root_.List.cons
@_root_.String
"jsconv"
(@_root_.List.cons
@_root_.String
"lor"
(@_root_.List.cons
@_root_.String
"lse"
(@_root_.List.cons
@_root_.String
"lse2"
(@_root_.List.cons
@_root_.String
"mpam"
(@_root_.List.cons
@_root_.String
"neon"
(@_root_.List.cons
@_root_.String
"nv"
(@_root_.List.cons
@_root_.String
"pan"
(@_root_.List.cons
@_root_.String
"pan_rwv"
(@_root_.List.cons
@_root_.String
"pauth"
(@_root_.List.cons
@_root_.String
"perfmon"
(@_root_.List.cons
@_root_.String
"predres"
(@_root_.List.cons
@_root_.String
"ras"
(@_root_.List.cons
@_root_.String
"rcpc"
(@_root_.List.cons
@_root_.String
"rcpc_immo"
(@_root_.List.cons
@_root_.String
"rdm"
(@_root_.List.cons
@_root_.String
"sb"
(@_root_.List.cons
@_root_.String
"sel2"
(@_root_.List.cons
@_root_.String
"sha2"
(@_root_.List.cons
@_root_.String
"sha3"
(@_root_.List.cons
@_root_.String
"specrestrict"
(@_root_.List.cons
@_root_.String
"ssbs"
(@_root_.List.cons
@_root_.String
"store_pair_suppress"
(@_root_.List.cons
@_root_.String
"tlb_rmi"
(@_root_.List.cons
@_root_.String
"tracev8_4"
(@_root_.List.cons
@_root_.String
"uaops"
(@_root_.List.cons
@_root_.String
"v8_1a"
(@_root_.List.cons
@_root_.String
"v8_2a"
(@_root_.List.cons
@_root_.String
"v8_3a"
(@_root_.List.cons
@_root_.String
"v8_4a"
(@_root_.List.cons
@_root_.String
"v8a"
(@_root_.List.cons
@_root_.String
"vh"
(@_root_.List.cons
@_root_.String
"zcm_fpr64"
(@_root_.List.cons
@_root_.String
"zcm_gpr64"
(@_root_.List.cons
@_root_.String
"zcz"
(@_root_.List.cons
@_root_.String
"zcz_gp"
(@_root_.List.nil
@_root_.String)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
(@_root_.Option.some
@_root_.Bool
@_root_.Bool.true)
@_root_.Air2Lean.FloatSemantics.ieee)

noncomputable def shared_1 : @_root_.Air2Lean.Layout :=
(@_root_.Air2Lean.Layout.mk
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))
(@_root_.List.toArray
@_root_.Nat
(@_root_.List.nil
@_root_.Nat))
(@_root_.Option.none
@_root_.Nat)
@_root_.Bool.false
(@_root_.Option.none
@_root_.Nat)
(@_root_.Option.none
@_root_.Air2Lean.SentinelItem)
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Option.none
@_root_.Nat)
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
(@_root_.List.nil
@_root_.Nat)
(@_root_.List.toArray
@_root_.String
(@_root_.List.nil
@_root_.String)))

noncomputable def shared_2 : @_root_.Air2Lean.Layout :=
(@_root_.Air2Lean.Layout.mk
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))
(@_root_.List.toArray
@_root_.Nat
(@_root_.List.cons
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.List.nil
@_root_.Nat)))
(@_root_.Option.none
@_root_.Nat)
@_root_.Bool.false
(@_root_.Option.none
@_root_.Nat)
(@_root_.Option.none
@_root_.Air2Lean.SentinelItem)
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Option.none
@_root_.Nat)
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
(@_root_.List.nil
@_root_.Nat)
(@_root_.List.toArray
@_root_.String
(@_root_.List.nil
@_root_.String)))

noncomputable def shared_3 : @_root_.Air2Lean.Layout :=
(@_root_.Air2Lean.Layout.mk
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
(@_root_.List.toArray
@_root_.Nat
(@_root_.List.nil
@_root_.Nat))
(@_root_.Option.none
@_root_.Nat)
@_root_.Bool.false
(@_root_.Option.none
@_root_.Nat)
(@_root_.Option.none
@_root_.Air2Lean.SentinelItem)
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Option.none
@_root_.Nat)
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
(@_root_.List.nil
@_root_.Nat)
(@_root_.List.toArray
@_root_.String
(@_root_.List.nil
@_root_.String)))

noncomputable def shared_4 : @_root_.Air2Lean.Layout :=
(@_root_.Air2Lean.Layout.mk
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8))))
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8))))
(@_root_.List.toArray
@_root_.Nat
(@_root_.List.nil
@_root_.Nat))
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))
@_root_.Bool.false
(@_root_.Option.none
@_root_.Nat)
(@_root_.Option.none
@_root_.Air2Lean.SentinelItem)
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Option.none
@_root_.Nat)
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
(@_root_.List.nil
@_root_.Nat)
(@_root_.List.toArray
@_root_.String
(@_root_.List.nil
@_root_.String)))

noncomputable def shared_5 : @_root_.Air2Lean.Layout :=
(@_root_.Air2Lean.Layout.mk
(@_root_.Option.none
@_root_.Nat)
(@_root_.Option.none
@_root_.Nat)
(@_root_.List.toArray
@_root_.Nat
(@_root_.List.nil
@_root_.Nat))
(@_root_.Option.none
@_root_.Nat)
@_root_.Bool.false
(@_root_.Option.none
@_root_.Nat)
(@_root_.Option.none
@_root_.Air2Lean.SentinelItem)
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Option.none
@_root_.Nat)
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
(@_root_.List.nil
@_root_.Nat)
(@_root_.List.toArray
@_root_.String
(@_root_.List.nil
@_root_.String)))

noncomputable def shared_6 : @_root_.Air2Lean.RawValues :=
(@_root_.Air2Lean.RawValues.mk
(@_root_.List.toArray
@_root_.Nat
(@_root_.List.nil
@_root_.Nat))
(@_root_.List.toArray
@_root_.Nat
(@_root_.List.nil
@_root_.Nat))
(@_root_.List.toArray
@_root_.Nat
(@_root_.List.nil
@_root_.Nat))
@_root_.Bool.false
(@_root_.List.toArray
@_root_.String
(@_root_.List.nil
@_root_.String))
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat))))

noncomputable def shared_7 : @_root_.Air2Lean.Ty :=
(@_root_.Air2Lean.Ty.struct
"Thread.SpawnConfig"
"auto"
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"stack_size"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14))))
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"allocator"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat))))))

noncomputable def shared_8 : (@_root_.Array
(@_root_.Prod
@_root_.String
@_root_.Int)) :=
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Int)
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Int)
(@_root_.Prod.mk
@_root_.String
@_root_.Int
"unordered"
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 0)
(@_root_.instOfNat
(nat_lit 0))))
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Int)
(@_root_.Prod.mk
@_root_.String
@_root_.Int
"monotonic"
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 1)
(@_root_.instOfNat
(nat_lit 1))))
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Int)
(@_root_.Prod.mk
@_root_.String
@_root_.Int
"acquire"
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 2)
(@_root_.instOfNat
(nat_lit 2))))
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Int)
(@_root_.Prod.mk
@_root_.String
@_root_.Int
"release"
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 3)
(@_root_.instOfNat
(nat_lit 3))))
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Int)
(@_root_.Prod.mk
@_root_.String
@_root_.Int
"acq_rel"
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 4)
(@_root_.instOfNat
(nat_lit 4))))
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Int)
(@_root_.Prod.mk
@_root_.String
@_root_.Int
"seq_cst"
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 5)
(@_root_.instOfNat
(nat_lit 5))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Int)))))))))

noncomputable def shared_9 : (@_root_.Array
@_root_.Air2Lean.Ty) :=
(@_root_.List.toArray
@_root_.Air2Lean.Ty
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.errorUnion
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.void
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.int
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 32)
(@_root_.instOfNatNat
(nat_lit 32))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.struct
"atomic.Value(u32)"
"extern"
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"raw"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn (u32) atomic.Value(u32)")
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 29)
(@_root_.instOfNatNat
(nat_lit 29))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.tuple
(@_root_.List.toArray
@_root_.Nat
(@_root_.List.cons
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.List.nil
@_root_.Nat))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.errorUnion
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn (Thread.SpawnConfig, struct { *atomics.MpCtx }) error{LockedMemoryLimitExceeded,OutOfMemory,SystemResources,ThreadQuotaExceeded,Unexpected}!Thread")
(@_root_.List.cons
@_root_.Air2Lean.Ty
shared_7
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.int
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 64)
(@_root_.instOfNatNat
(nat_lit 64))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.optional
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 30)
(@_root_.instOfNatNat
(nat_lit 30))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.thread
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.errorSet
(@_root_.Option.some
(@_root_.Array
@_root_.String)
(@_root_.List.toArray
@_root_.String
(@_root_.List.cons
@_root_.String
"LockedMemoryLimitExceeded"
(@_root_.List.cons
@_root_.String
"OutOfMemory"
(@_root_.List.cons
@_root_.String
"SystemResources"
(@_root_.List.cons
@_root_.String
"ThreadQuotaExceeded"
(@_root_.List.cons
@_root_.String
"Unexpected"
(@_root_.List.nil
@_root_.String)))))))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.errorSet
(@_root_.Option.some
(@_root_.Array
@_root_.String)
(@_root_.List.toArray
@_root_.String
(@_root_.List.cons
@_root_.String
"LockedMemoryLimitExceeded"
(@_root_.List.cons
@_root_.String
"OutOfMemory"
(@_root_.List.cons
@_root_.String
"SystemResources"
(@_root_.List.cons
@_root_.String
"ThreadQuotaExceeded"
(@_root_.List.cons
@_root_.String
"Unexpected"
(@_root_.List.nil
@_root_.String)))))))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.noreturn
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.enum
"builtin.AtomicOrder"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 32)
(@_root_.instOfNatNat
(nat_lit 32)))
@_root_.Bool.true
shared_8)
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 22)
(@_root_.instOfNatNat
(nat_lit 22))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 22)
(@_root_.instOfNatNat
(nat_lit 22))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.bool
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn (Thread) void")
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.struct
"atomics.MpCtx"
"auto"
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"data"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"flag"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat))))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.struct
"mem.Allocator"
"auto"
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"ptr"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 33)
(@_root_.instOfNatNat
(nat_lit 33))))
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"vtable"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 34)
(@_root_.instOfNatNat
(nat_lit 34))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat))))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.struct
"Thread.PosixThreadImpl"
"auto"
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"handle"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 35)
(@_root_.instOfNatNat
(nat_lit 35))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.int
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 36)
(@_root_.instOfNatNat
(nat_lit 36))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 37)
(@_root_.instOfNatNat
(nat_lit 37))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 38)
(@_root_.instOfNatNat
(nat_lit 38))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.opaque
"anyopaque")
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.struct
"mem.Allocator.VTable"
"auto"
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"alloc"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 39)
(@_root_.instOfNatNat
(nat_lit 39))))
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"resize"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 40)
(@_root_.instOfNatNat
(nat_lit 40))))
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"remap"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 41)
(@_root_.instOfNatNat
(nat_lit 41))))
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"free"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 42)
(@_root_.instOfNatNat
(nat_lit 42))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat))))))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.opaque
"c.pthread_t__opaque_1")
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 43)
(@_root_.instOfNatNat
(nat_lit 43))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 44)
(@_root_.instOfNatNat
(nat_lit 44))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 45)
(@_root_.instOfNatNat
(nat_lit 45))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 46)
(@_root_.instOfNatNat
(nat_lit 46))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn (*anyopaque, usize, mem.Alignment, usize) ?[*]u8")
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn (*anyopaque, []u8, mem.Alignment, usize, usize) bool")
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn (*anyopaque, []u8, mem.Alignment, usize, usize) ?[*]u8")
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn (*anyopaque, []u8, mem.Alignment, usize) void")
(@_root_.List.nil
@_root_.Air2Lean.Ty)))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def shared_10 : @_root_.Air2Lean.Layout :=
(@_root_.Air2Lean.Layout.mk
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8))))
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))
(@_root_.List.toArray
@_root_.Nat
(@_root_.List.nil
@_root_.Nat))
(@_root_.Option.none
@_root_.Nat)
@_root_.Bool.false
(@_root_.Option.none
@_root_.Nat)
(@_root_.Option.none
@_root_.Air2Lean.SentinelItem)
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Option.none
@_root_.Nat)
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
(@_root_.List.nil
@_root_.Nat)
(@_root_.List.toArray
@_root_.String
(@_root_.List.nil
@_root_.String)))

noncomputable def shared_11 : @_root_.Air2Lean.Layout :=
(@_root_.Air2Lean.Layout.mk
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8))))
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8))))
(@_root_.List.toArray
@_root_.Nat
(@_root_.List.nil
@_root_.Nat))
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8))))
@_root_.Bool.false
(@_root_.Option.none
@_root_.Nat)
(@_root_.Option.none
@_root_.Air2Lean.SentinelItem)
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Option.none
@_root_.Nat)
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
(@_root_.List.nil
@_root_.Nat)
(@_root_.List.toArray
@_root_.String
(@_root_.List.nil
@_root_.String)))

noncomputable def shared_12 : @_root_.Air2Lean.Layout :=
(@_root_.Air2Lean.Layout.mk
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8))))
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8))))
(@_root_.List.toArray
@_root_.Nat
(@_root_.List.cons
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.List.nil
@_root_.Nat)))
(@_root_.Option.none
@_root_.Nat)
@_root_.Bool.false
(@_root_.Option.none
@_root_.Nat)
(@_root_.Option.none
@_root_.Air2Lean.SentinelItem)
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Option.none
@_root_.Nat)
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
(@_root_.List.nil
@_root_.Nat)
(@_root_.List.toArray
@_root_.String
(@_root_.List.nil
@_root_.String)))

noncomputable def shared_13 : @_root_.Air2Lean.Layout :=
(@_root_.Air2Lean.Layout.mk
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8))))
(@_root_.List.toArray
@_root_.Nat
(@_root_.List.nil
@_root_.Nat))
(@_root_.Option.none
@_root_.Nat)
@_root_.Bool.false
(@_root_.Option.none
@_root_.Nat)
(@_root_.Option.none
@_root_.Air2Lean.SentinelItem)
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Option.none
@_root_.Nat)
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
(@_root_.List.nil
@_root_.Nat)
(@_root_.List.toArray
@_root_.String
(@_root_.List.nil
@_root_.String)))

noncomputable def shared_14 : @_root_.Air2Lean.Layout :=
(@_root_.Air2Lean.Layout.mk
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 32)
(@_root_.instOfNatNat
(nat_lit 32))))
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8))))
(@_root_.List.toArray
@_root_.Nat
(@_root_.List.cons
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.List.cons
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.List.nil
@_root_.Nat))))
(@_root_.Option.none
@_root_.Nat)
@_root_.Bool.false
(@_root_.Option.none
@_root_.Nat)
(@_root_.Option.none
@_root_.Air2Lean.SentinelItem)
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Option.none
@_root_.Nat)
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
(@_root_.List.nil
@_root_.Nat)
(@_root_.List.toArray
@_root_.String
(@_root_.List.nil
@_root_.String)))

noncomputable def shared_15 : @_root_.Air2Lean.Layout :=
(@_root_.Air2Lean.Layout.mk
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8))))
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8))))
(@_root_.List.toArray
@_root_.Nat
(@_root_.List.nil
@_root_.Nat))
(@_root_.Option.none
@_root_.Nat)
@_root_.Bool.false
(@_root_.Option.none
@_root_.Nat)
(@_root_.Option.none
@_root_.Air2Lean.SentinelItem)
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Option.none
@_root_.Nat)
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
(@_root_.List.nil
@_root_.Nat)
(@_root_.List.toArray
@_root_.String
(@_root_.List.nil
@_root_.String)))

noncomputable def shared_16 : @_root_.Air2Lean.Layout :=
(@_root_.Air2Lean.Layout.mk
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 24)
(@_root_.instOfNatNat
(nat_lit 24))))
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8))))
(@_root_.List.toArray
@_root_.Nat
(@_root_.List.nil
@_root_.Nat))
(@_root_.Option.none
@_root_.Nat)
@_root_.Bool.false
(@_root_.Option.none
@_root_.Nat)
(@_root_.Option.none
@_root_.Air2Lean.SentinelItem)
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Option.none
@_root_.Nat)
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
(@_root_.List.nil
@_root_.Nat)
(@_root_.List.toArray
@_root_.String
(@_root_.List.nil
@_root_.String)))

noncomputable def shared_17 : @_root_.Air2Lean.Layout :=
(@_root_.Air2Lean.Layout.mk
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
(@_root_.List.toArray
@_root_.Nat
(@_root_.List.nil
@_root_.Nat))
(@_root_.Option.none
@_root_.Nat)
@_root_.Bool.false
(@_root_.Option.none
@_root_.Nat)
(@_root_.Option.none
@_root_.Air2Lean.SentinelItem)
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Option.none
@_root_.Nat)
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
(@_root_.List.nil
@_root_.Nat)
(@_root_.List.toArray
@_root_.String
(@_root_.List.nil
@_root_.String)))

noncomputable def shared_18 : @_root_.Air2Lean.Layout :=
(@_root_.Air2Lean.Layout.mk
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
(@_root_.List.toArray
@_root_.Nat
(@_root_.List.nil
@_root_.Nat))
(@_root_.Option.none
@_root_.Nat)
@_root_.Bool.false
(@_root_.Option.none
@_root_.Nat)
(@_root_.Option.none
@_root_.Air2Lean.SentinelItem)
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Option.none
@_root_.Nat)
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
(@_root_.List.nil
@_root_.Nat)
(@_root_.List.toArray
@_root_.String
(@_root_.List.nil
@_root_.String)))

noncomputable def shared_19 : @_root_.Air2Lean.Layout :=
(@_root_.Air2Lean.Layout.mk
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8))))
(@_root_.List.toArray
@_root_.Nat
(@_root_.List.cons
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.List.cons
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.List.nil
@_root_.Nat))))
(@_root_.Option.none
@_root_.Nat)
@_root_.Bool.false
(@_root_.Option.none
@_root_.Nat)
(@_root_.Option.none
@_root_.Air2Lean.SentinelItem)
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Option.none
@_root_.Nat)
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
(@_root_.List.nil
@_root_.Nat)
(@_root_.List.toArray
@_root_.String
(@_root_.List.nil
@_root_.String)))

noncomputable def shared_20 : @_root_.Air2Lean.Layout :=
(@_root_.Air2Lean.Layout.mk
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8))))
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8))))
(@_root_.List.toArray
@_root_.Nat
(@_root_.List.nil
@_root_.Nat))
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
@_root_.Bool.false
(@_root_.Option.none
@_root_.Nat)
(@_root_.Option.none
@_root_.Air2Lean.SentinelItem)
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Option.none
@_root_.Nat)
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
(@_root_.List.nil
@_root_.Nat)
(@_root_.List.toArray
@_root_.String
(@_root_.List.nil
@_root_.String)))

noncomputable def shared_21 : @_root_.Air2Lean.Layout :=
(@_root_.Air2Lean.Layout.mk
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 32)
(@_root_.instOfNatNat
(nat_lit 32))))
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8))))
(@_root_.List.toArray
@_root_.Nat
(@_root_.List.cons
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.List.cons
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.List.cons
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16)))
(@_root_.List.cons
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 24)
(@_root_.instOfNatNat
(nat_lit 24)))
(@_root_.List.nil
@_root_.Nat))))))
(@_root_.Option.none
@_root_.Nat)
@_root_.Bool.false
(@_root_.Option.none
@_root_.Nat)
(@_root_.Option.none
@_root_.Air2Lean.SentinelItem)
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Option.none
@_root_.Nat)
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
(@_root_.List.nil
@_root_.Nat)
(@_root_.List.toArray
@_root_.String
(@_root_.List.nil
@_root_.String)))

noncomputable def shared_22 : (@_root_.Array
@_root_.Air2Lean.Layout) :=
(@_root_.List.toArray
@_root_.Air2Lean.Layout
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_3
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_4
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_1
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_4
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_2
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_12
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_13
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_14
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_15
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_16
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_12
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_17
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_17
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_4
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_18
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_4
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_18
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_19
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_19
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_12
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_18
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_20
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_20
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_21
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_15
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_15
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_15
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_15
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.nil
@_root_.Air2Lean.Layout)))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def shared_23 : @_root_.Air2Lean.Ty :=
(@_root_.Air2Lean.Ty.struct
"atomic.Value(u32)"
"extern"
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"raw"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))))

noncomputable def shared_24 : (@_root_.Array
@_root_.Air2Lean.Ty) :=
(@_root_.List.toArray
@_root_.Air2Lean.Ty
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.void
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.int
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 32)
(@_root_.instOfNatNat
(nat_lit 32))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.enum
"builtin.AtomicOrder"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14)))
@_root_.Bool.true
shared_8)
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.noreturn
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.struct
"atomics.MpCtx"
"auto"
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"data"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5))))
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"flag"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat))))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
shared_23
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.int
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3))))
(@_root_.List.nil
@_root_.Air2Lean.Ty)))))))))))))))))

noncomputable def shared_25 : (@_root_.Array
@_root_.Air2Lean.Layout) :=
(@_root_.List.toArray
@_root_.Air2Lean.Layout
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_3
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_4
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_1
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_4
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_18
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_19
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_2
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_18
(@_root_.List.nil
@_root_.Air2Lean.Layout)))))))))))))))))

noncomputable def shared_26 : @_root_.Air2Lean.Layout :=
(@_root_.Air2Lean.Layout.mk
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))
(@_root_.List.toArray
@_root_.Nat
(@_root_.List.cons
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.List.cons
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.List.nil
@_root_.Nat))))
(@_root_.Option.none
@_root_.Nat)
@_root_.Bool.false
(@_root_.Option.none
@_root_.Nat)
(@_root_.Option.none
@_root_.Air2Lean.SentinelItem)
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Option.none
@_root_.Nat)
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
(@_root_.List.nil
@_root_.Nat)
(@_root_.List.toArray
@_root_.String
(@_root_.List.nil
@_root_.String)))

noncomputable def shared_27 : @_root_.Air2Lean.Layout :=
(@_root_.Air2Lean.Layout.mk
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12))))
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))
(@_root_.List.toArray
@_root_.Nat
(@_root_.List.nil
@_root_.Nat))
(@_root_.Option.none
@_root_.Nat)
@_root_.Bool.false
(@_root_.Option.none
@_root_.Nat)
(@_root_.Option.none
@_root_.Air2Lean.SentinelItem)
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Option.none
@_root_.Nat)
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
(@_root_.List.nil
@_root_.Nat)
(@_root_.List.toArray
@_root_.String
(@_root_.List.nil
@_root_.String)))

noncomputable def shared_28 : @_root_.Air2Lean.Layout :=
(@_root_.Air2Lean.Layout.mk
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 24)
(@_root_.instOfNatNat
(nat_lit 24))))
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8))))
(@_root_.List.toArray
@_root_.Nat
(@_root_.List.cons
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.List.cons
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.List.cons
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16)))
(@_root_.List.nil
@_root_.Nat)))))
(@_root_.Option.none
@_root_.Nat)
@_root_.Bool.false
(@_root_.Option.none
@_root_.Nat)
(@_root_.Option.none
@_root_.Air2Lean.SentinelItem)
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Option.none
@_root_.Nat)
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
(@_root_.List.nil
@_root_.Nat)
(@_root_.List.toArray
@_root_.String
(@_root_.List.nil
@_root_.String)))

noncomputable def shared_29 : @_root_.Air2Lean.Ty :=
(@_root_.Air2Lean.Ty.struct
"atomic.Value(u32)"
"extern"
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"raw"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))))

attribute [local air_sem] shared_0 shared_1 shared_2 shared_3 shared_4 shared_5 shared_6 shared_7 shared_8 shared_9 shared_10 shared_11 shared_12 shared_13 shared_14 shared_15 shared_16 shared_17 shared_18 shared_19 shared_20 shared_21 shared_22 shared_23 shared_24 shared_25 shared_26 shared_27 shared_28 shared_29

noncomputable def source_0 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
shared_0
"atomic.Value(u32).init"
(@_root_.List.toArray
@_root_.Nat
(@_root_.List.cons
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.List.nil
@_root_.Nat)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.arg
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
@_root_.Air2Lean.Op.alloc)
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.retLoad
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Ty
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.int
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 32)
(@_root_.instOfNatNat
(nat_lit 32))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.struct
"atomic.Value(u32)"
"extern"
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"raw"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.void
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.noreturn
(@_root_.List.nil
@_root_.Air2Lean.Ty))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Layout
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_1
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_2
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_3
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_4
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_4
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.nil
@_root_.Air2Lean.Layout))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Global
(@_root_.List.nil
@_root_.Air2Lean.Global))
(@_root_.List.toArray
@_root_.Air2Lean.Identity.Record
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"atomic.Value(u32).init"
(@_root_.Option.some
@_root_.String
"std")
"atomic.Value(u32).init"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"atomic.Value(u32)"
(@_root_.Option.some
@_root_.String
"std")
"atomic.Value(u32)"
(@_root_.Option.none
@_root_.String))
(@_root_.List.nil
@_root_.Air2Lean.Identity.Record))))
(@_root_.List.toArray
@_root_.Air2Lean.ExternDecl
(@_root_.List.nil
@_root_.Air2Lean.ExternDecl))
(@_root_.Option.none
@_root_.Air2Lean.ExportDecl)
(@_root_.List.toArray
@_root_.Nat
(@_root_.List.nil
@_root_.Nat))
(@_root_.List.toArray
@_root_.String
(@_root_.List.cons
@_root_.String
"for_len"
(@_root_.List.cons
@_root_.String
"copy_len"
(@_root_.List.cons
@_root_.String
"slice_end"
(@_root_.List.cons
@_root_.String
"slice_sentinel"
(@_root_.List.cons
@_root_.String
"slice_nonnull"
(@_root_.List.nil
@_root_.String)))))))
(@_root_.List.toArray
@_root_.Air2Lean.ConstProjection
(@_root_.List.nil
@_root_.Air2Lean.ConstProjection))
(@_root_.List.toArray
@_root_.Air2Lean.FnSig
(@_root_.List.nil
@_root_.Air2Lean.FnSig))
@_root_.Air2Lean.IoModel.std
"macos"
(@_root_.Option.some
@_root_.String
"[\"0.16.0\",\"aarch64-macos.13.0...15.6-none\",\"none\",\"apple_m1\",[\"aes\",\"aggressive_fma\",\"alternate_sextload_cvt_f32_pattern\",\"altnzcv\",\"am\",\"arith_bcc_fusion\",\"arith_cbz_fusion\",\"ccdp\",\"ccidx\",\"ccpp\",\"complxnum\",\"contextidr_el2\",\"crc\",\"disable_latency_sched_heuristic\",\"dit\",\"dotprod\",\"el2vmsa\",\"el3\",\"flagm\",\"fp16fml\",\"fp_armv8\",\"fptoint\",\"fullfp16\",\"fuse_address\",\"fuse_aes\",\"fuse_arith_logic\",\"fuse_crypto_eor\",\"fuse_csel\",\"fuse_literals\",\"jsconv\",\"lor\",\"lse\",\"lse2\",\"mpam\",\"neon\",\"nv\",\"pan\",\"pan_rwv\",\"pauth\",\"perfmon\",\"predres\",\"ras\",\"rcpc\",\"rcpc_immo\",\"rdm\",\"sb\",\"sel2\",\"sha2\",\"sha3\",\"specrestrict\",\"ssbs\",\"store_pair_suppress\",\"tlb_rmi\",\"tracev8_4\",\"uaops\",\"v8_1a\",\"v8_2a\",\"v8_3a\",\"v8_4a\",\"v8a\",\"vh\",\"zcm_fpr64\",\"zcm_gpr64\",\"zcz\",\"zcz_gp\"],\"ReleaseSafe\",\"stage2_llvm\",true,\"static\"]")
(@_root_.Option.none
(@_root_.Array
@_root_.String))
(@_root_.List.toArray
@_root_.String
(@_root_.List.nil
@_root_.String))
(@_root_.List.toArray
@_root_.Air2Lean.AbiCall
(@_root_.List.nil
@_root_.Air2Lean.AbiCall))
shared_6
(@_root_.Air2Lean.NameBlocks.mk
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))))

noncomputable def source_1 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
shared_0
"atomics.mpRelAcq"
(@_root_.List.toArray
@_root_.Nat
(@_root_.List.nil
@_root_.Nat))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 31)
(@_root_.instOfNatNat
(nat_lit 31)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
@_root_.Air2Lean.Op.alloc)
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 0)
(@_root_.instOfNat
(nat_lit 0))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 32)
(@_root_.instOfNatNat
(nat_lit 32)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"data")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 33)
(@_root_.instOfNatNat
(nat_lit 33)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
@_root_.Air2Lean.Op.alloc)
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 34)
(@_root_.instOfNatNat
(nat_lit 34)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"atomic.Value(u32).init"
@_root_.Bool.false
(@_root_.Option.none
@_root_.String))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 0)
(@_root_.instOfNat
(nat_lit 0))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 35)
(@_root_.instOfNatNat
(nat_lit 35)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"flag")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 36)
(@_root_.instOfNatNat
(nat_lit 36)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
@_root_.Air2Lean.Op.alloc)
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8))))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 37)
(@_root_.instOfNatNat
(nat_lit 37)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"c")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 38)
(@_root_.instOfNatNat
(nat_lit 38)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.Air2Lean.Op.aggregateInit
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 39)
(@_root_.instOfNatNat
(nat_lit 39)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"Thread.spawn__anon_ae7cf9c7699f"
@_root_.Bool.false
(@_root_.Option.some
@_root_.String
"atomics.mpWriter"))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.agg
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13)))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 16777216)
(@_root_.instOfNat
(nat_lit 16777216))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.optNull
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10))))
(@_root_.List.nil
@_root_.Air2Lean.Val))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16)))
(@_root_.Air2Lean.Op.try
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11))))
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17)))
(@_root_.Air2Lean.Op.errCode
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 40)
(@_root_.instOfNatNat
(nat_lit 40)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18)))
(@_root_.Air2Lean.Op.bitcast
@_root_.Bool.false
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.wrapErr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 41)
(@_root_.instOfNatNat
(nat_lit 41)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"h")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 42)
(@_root_.instOfNatNat
(nat_lit 42)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.Air2Lean.Op.block
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 43)
(@_root_.instOfNatNat
(nat_lit 43)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 22)
(@_root_.instOfNatNat
(nat_lit 22)))
(@_root_.Air2Lean.Op.bitcast
@_root_.Bool.false
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 44)
(@_root_.instOfNatNat
(nat_lit 44)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.Air2Lean.Op.block
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 45)
(@_root_.instOfNatNat
(nat_lit 45)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"self")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 46)
(@_root_.instOfNatNat
(nat_lit 46)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"order")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.enumTag
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 23)
(@_root_.instOfNatNat
(nat_lit 23)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 2)
(@_root_.instOfNat
(nat_lit 2)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 47)
(@_root_.instOfNatNat
(nat_lit 47)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 20)
(@_root_.instOfNatNat
(nat_lit 20)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 26)
(@_root_.instOfNatNat
(nat_lit 26)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 21)
(@_root_.instOfNatNat
(nat_lit 21)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.Air2Lean.Op.atomicLoad
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 20)
(@_root_.instOfNatNat
(nat_lit 20))))
@_root_.Air2Lean.AtomicOrder.acquire))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 48)
(@_root_.instOfNatNat
(nat_lit 48)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 22)
(@_root_.instOfNatNat
(nat_lit 22)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19)))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 21)
(@_root_.instOfNatNat
(nat_lit 21))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 23)
(@_root_.instOfNatNat
(nat_lit 23)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 27)
(@_root_.instOfNatNat
(nat_lit 27)))
(@_root_.Air2Lean.Op.cmp
@_root_.Air2Lean.CmpOp.eq
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19))))
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 1)
(@_root_.instOfNat
(nat_lit 1))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 24)
(@_root_.instOfNatNat
(nat_lit 24)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19)))
(@_root_.Air2Lean.Op.condBr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 23)
(@_root_.instOfNatNat
(nat_lit 23))))
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 25)
(@_root_.instOfNatNat
(nat_lit 25)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.Air2Lean.Op.load
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 26)
(@_root_.instOfNatNat
(nat_lit 26)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17)))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 25)
(@_root_.instOfNatNat
(nat_lit 25))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 27)
(@_root_.instOfNatNat
(nat_lit 27)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17)))
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 0)
(@_root_.instOfNat
(nat_lit 0))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 49)
(@_root_.instOfNatNat
(nat_lit 49)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"r")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 50)
(@_root_.instOfNatNat
(nat_lit 50)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 51)
(@_root_.instOfNatNat
(nat_lit 51)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 28)
(@_root_.instOfNatNat
(nat_lit 28)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"Thread.join"
@_root_.Bool.false
(@_root_.Option.none
@_root_.String))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 52)
(@_root_.instOfNatNat
(nat_lit 52)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 29)
(@_root_.instOfNatNat
(nat_lit 29)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.wrapErrPayload
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 30)
(@_root_.instOfNatNat
(nat_lit 30)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 29)
(@_root_.instOfNatNat
(nat_lit 29))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))))))))))))))))))))))))))))))
shared_9
shared_22
(@_root_.List.toArray
@_root_.Air2Lean.Global
(@_root_.List.nil
@_root_.Air2Lean.Global))
(@_root_.List.toArray
@_root_.Air2Lean.Identity.Record
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"atomics.mpRelAcq"
(@_root_.Option.some
@_root_.String
"root")
"atomics.mpRelAcq"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"atomic.Value(u32)"
(@_root_.Option.some
@_root_.String
"std")
"atomic.Value(u32)"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"Thread.SpawnConfig"
(@_root_.Option.some
@_root_.String
"std")
"Thread.SpawnConfig"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"Thread"
(@_root_.Option.some
@_root_.String
"std")
"Thread"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"builtin.AtomicOrder"
(@_root_.Option.some
@_root_.String
"std")
"builtin.AtomicOrder"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"atomics.MpCtx"
(@_root_.Option.some
@_root_.String
"root")
"atomics.MpCtx"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"mem.Allocator"
(@_root_.Option.some
@_root_.String
"std")
"mem.Allocator"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"Thread.PosixThreadImpl"
(@_root_.Option.some
@_root_.String
"std")
"Thread.PosixThreadImpl"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"mem.Allocator.VTable"
(@_root_.Option.some
@_root_.String
"std")
"mem.Allocator.VTable"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"c.pthread_t__opaque_1"
(@_root_.Option.some
@_root_.String
"std")
"c.pthread_t__opaque_1"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"atomic.Value(u32).init"
(@_root_.Option.some
@_root_.String
"std")
"atomic.Value(u32).init"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"Thread.spawn__anon_ae7cf9c7699f"
(@_root_.Option.some
@_root_.String
"std")
"Thread.spawn__anon_ae7cf9c7699f"
(@_root_.Option.some
@_root_.String
"ae7cf9c7699fb6750d8020e8eecc050a89c2f79f8b5e11b3fbe35a69d5f0ba4f"))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"atomics.mpWriter"
(@_root_.Option.some
@_root_.String
"root")
"atomics.mpWriter"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"Thread.join"
(@_root_.Option.some
@_root_.String
"std")
"Thread.join"
(@_root_.Option.none
@_root_.String))
(@_root_.List.nil
@_root_.Air2Lean.Identity.Record))))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.ExternDecl
(@_root_.List.nil
@_root_.Air2Lean.ExternDecl))
(@_root_.Option.none
@_root_.Air2Lean.ExportDecl)
(@_root_.List.toArray
@_root_.Nat
(@_root_.List.nil
@_root_.Nat))
(@_root_.List.toArray
@_root_.String
(@_root_.List.cons
@_root_.String
"for_len"
(@_root_.List.cons
@_root_.String
"copy_len"
(@_root_.List.cons
@_root_.String
"slice_end"
(@_root_.List.cons
@_root_.String
"slice_sentinel"
(@_root_.List.cons
@_root_.String
"slice_nonnull"
(@_root_.List.nil
@_root_.String)))))))
(@_root_.List.toArray
@_root_.Air2Lean.ConstProjection
(@_root_.List.nil
@_root_.Air2Lean.ConstProjection))
(@_root_.List.toArray
@_root_.Air2Lean.FnSig
(@_root_.List.nil
@_root_.Air2Lean.FnSig))
@_root_.Air2Lean.IoModel.std
"macos"
(@_root_.Option.some
@_root_.String
"[\"0.16.0\",\"aarch64-macos.13.0...15.6-none\",\"none\",\"apple_m1\",[\"aes\",\"aggressive_fma\",\"alternate_sextload_cvt_f32_pattern\",\"altnzcv\",\"am\",\"arith_bcc_fusion\",\"arith_cbz_fusion\",\"ccdp\",\"ccidx\",\"ccpp\",\"complxnum\",\"contextidr_el2\",\"crc\",\"disable_latency_sched_heuristic\",\"dit\",\"dotprod\",\"el2vmsa\",\"el3\",\"flagm\",\"fp16fml\",\"fp_armv8\",\"fptoint\",\"fullfp16\",\"fuse_address\",\"fuse_aes\",\"fuse_arith_logic\",\"fuse_crypto_eor\",\"fuse_csel\",\"fuse_literals\",\"jsconv\",\"lor\",\"lse\",\"lse2\",\"mpam\",\"neon\",\"nv\",\"pan\",\"pan_rwv\",\"pauth\",\"perfmon\",\"predres\",\"ras\",\"rcpc\",\"rcpc_immo\",\"rdm\",\"sb\",\"sel2\",\"sha2\",\"sha3\",\"specrestrict\",\"ssbs\",\"store_pair_suppress\",\"tlb_rmi\",\"tracev8_4\",\"uaops\",\"v8_1a\",\"v8_2a\",\"v8_3a\",\"v8_4a\",\"v8a\",\"vh\",\"zcm_fpr64\",\"zcm_gpr64\",\"zcz\",\"zcz_gp\"],\"ReleaseSafe\",\"stage2_llvm\",true,\"static\"]")
(@_root_.Option.none
(@_root_.Array
@_root_.String))
(@_root_.List.toArray
@_root_.String
(@_root_.List.nil
@_root_.String))
(@_root_.List.toArray
@_root_.Air2Lean.AbiCall
(@_root_.List.nil
@_root_.Air2Lean.AbiCall))
shared_6
(@_root_.Air2Lean.NameBlocks.mk
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))))

noncomputable def source_2 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
shared_0
"atomics.mpRelaxed"
(@_root_.List.toArray
@_root_.Nat
(@_root_.List.nil
@_root_.Nat))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 31)
(@_root_.instOfNatNat
(nat_lit 31)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
@_root_.Air2Lean.Op.alloc)
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 0)
(@_root_.instOfNat
(nat_lit 0))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 32)
(@_root_.instOfNatNat
(nat_lit 32)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"data")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 33)
(@_root_.instOfNatNat
(nat_lit 33)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
@_root_.Air2Lean.Op.alloc)
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 34)
(@_root_.instOfNatNat
(nat_lit 34)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"atomic.Value(u32).init"
@_root_.Bool.false
(@_root_.Option.none
@_root_.String))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 0)
(@_root_.instOfNat
(nat_lit 0))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 35)
(@_root_.instOfNatNat
(nat_lit 35)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"flag")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 36)
(@_root_.instOfNatNat
(nat_lit 36)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
@_root_.Air2Lean.Op.alloc)
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8))))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 37)
(@_root_.instOfNatNat
(nat_lit 37)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"c")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 38)
(@_root_.instOfNatNat
(nat_lit 38)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.Air2Lean.Op.aggregateInit
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 39)
(@_root_.instOfNatNat
(nat_lit 39)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"Thread.spawn__anon_4c903273ea32"
@_root_.Bool.false
(@_root_.Option.some
@_root_.String
"atomics.mpWriterRelaxed"))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.agg
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13)))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 16777216)
(@_root_.instOfNat
(nat_lit 16777216))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.optNull
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10))))
(@_root_.List.nil
@_root_.Air2Lean.Val))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16)))
(@_root_.Air2Lean.Op.try
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11))))
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17)))
(@_root_.Air2Lean.Op.errCode
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 40)
(@_root_.instOfNatNat
(nat_lit 40)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18)))
(@_root_.Air2Lean.Op.bitcast
@_root_.Bool.false
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.wrapErr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 41)
(@_root_.instOfNatNat
(nat_lit 41)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"h")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 42)
(@_root_.instOfNatNat
(nat_lit 42)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.Air2Lean.Op.block
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 43)
(@_root_.instOfNatNat
(nat_lit 43)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 22)
(@_root_.instOfNatNat
(nat_lit 22)))
(@_root_.Air2Lean.Op.bitcast
@_root_.Bool.false
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 44)
(@_root_.instOfNatNat
(nat_lit 44)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.Air2Lean.Op.block
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 45)
(@_root_.instOfNatNat
(nat_lit 45)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"self")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 46)
(@_root_.instOfNatNat
(nat_lit 46)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"order")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.enumTag
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 23)
(@_root_.instOfNatNat
(nat_lit 23)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 1)
(@_root_.instOfNat
(nat_lit 1)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 47)
(@_root_.instOfNatNat
(nat_lit 47)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 20)
(@_root_.instOfNatNat
(nat_lit 20)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 26)
(@_root_.instOfNatNat
(nat_lit 26)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 21)
(@_root_.instOfNatNat
(nat_lit 21)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.Air2Lean.Op.atomicLoad
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 20)
(@_root_.instOfNatNat
(nat_lit 20))))
@_root_.Air2Lean.AtomicOrder.monotonic))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 48)
(@_root_.instOfNatNat
(nat_lit 48)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 22)
(@_root_.instOfNatNat
(nat_lit 22)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19)))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 21)
(@_root_.instOfNatNat
(nat_lit 21))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 23)
(@_root_.instOfNatNat
(nat_lit 23)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 27)
(@_root_.instOfNatNat
(nat_lit 27)))
(@_root_.Air2Lean.Op.cmp
@_root_.Air2Lean.CmpOp.eq
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19))))
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 1)
(@_root_.instOfNat
(nat_lit 1))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 24)
(@_root_.instOfNatNat
(nat_lit 24)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19)))
(@_root_.Air2Lean.Op.condBr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 23)
(@_root_.instOfNatNat
(nat_lit 23))))
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 25)
(@_root_.instOfNatNat
(nat_lit 25)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.Air2Lean.Op.load
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 26)
(@_root_.instOfNatNat
(nat_lit 26)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17)))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 25)
(@_root_.instOfNatNat
(nat_lit 25))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 27)
(@_root_.instOfNatNat
(nat_lit 27)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17)))
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 0)
(@_root_.instOfNat
(nat_lit 0))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 49)
(@_root_.instOfNatNat
(nat_lit 49)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"r")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 50)
(@_root_.instOfNatNat
(nat_lit 50)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 51)
(@_root_.instOfNatNat
(nat_lit 51)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 28)
(@_root_.instOfNatNat
(nat_lit 28)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"Thread.join"
@_root_.Bool.false
(@_root_.Option.none
@_root_.String))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 52)
(@_root_.instOfNatNat
(nat_lit 52)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 29)
(@_root_.instOfNatNat
(nat_lit 29)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.wrapErrPayload
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 30)
(@_root_.instOfNatNat
(nat_lit 30)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 29)
(@_root_.instOfNatNat
(nat_lit 29))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))))))))))))))))))))))))))))))
shared_9
shared_22
(@_root_.List.toArray
@_root_.Air2Lean.Global
(@_root_.List.nil
@_root_.Air2Lean.Global))
(@_root_.List.toArray
@_root_.Air2Lean.Identity.Record
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"atomics.mpRelaxed"
(@_root_.Option.some
@_root_.String
"root")
"atomics.mpRelaxed"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"atomic.Value(u32)"
(@_root_.Option.some
@_root_.String
"std")
"atomic.Value(u32)"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"Thread.SpawnConfig"
(@_root_.Option.some
@_root_.String
"std")
"Thread.SpawnConfig"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"Thread"
(@_root_.Option.some
@_root_.String
"std")
"Thread"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"builtin.AtomicOrder"
(@_root_.Option.some
@_root_.String
"std")
"builtin.AtomicOrder"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"atomics.MpCtx"
(@_root_.Option.some
@_root_.String
"root")
"atomics.MpCtx"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"mem.Allocator"
(@_root_.Option.some
@_root_.String
"std")
"mem.Allocator"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"Thread.PosixThreadImpl"
(@_root_.Option.some
@_root_.String
"std")
"Thread.PosixThreadImpl"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"mem.Allocator.VTable"
(@_root_.Option.some
@_root_.String
"std")
"mem.Allocator.VTable"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"c.pthread_t__opaque_1"
(@_root_.Option.some
@_root_.String
"std")
"c.pthread_t__opaque_1"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"atomic.Value(u32).init"
(@_root_.Option.some
@_root_.String
"std")
"atomic.Value(u32).init"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"Thread.spawn__anon_4c903273ea32"
(@_root_.Option.some
@_root_.String
"std")
"Thread.spawn__anon_4c903273ea32"
(@_root_.Option.some
@_root_.String
"4c903273ea32ff5dd4d864ceeff2522e902b405537f5ceff94200cac064482ff"))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"atomics.mpWriterRelaxed"
(@_root_.Option.some
@_root_.String
"root")
"atomics.mpWriterRelaxed"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"Thread.join"
(@_root_.Option.some
@_root_.String
"std")
"Thread.join"
(@_root_.Option.none
@_root_.String))
(@_root_.List.nil
@_root_.Air2Lean.Identity.Record))))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.ExternDecl
(@_root_.List.nil
@_root_.Air2Lean.ExternDecl))
(@_root_.Option.none
@_root_.Air2Lean.ExportDecl)
(@_root_.List.toArray
@_root_.Nat
(@_root_.List.nil
@_root_.Nat))
(@_root_.List.toArray
@_root_.String
(@_root_.List.cons
@_root_.String
"for_len"
(@_root_.List.cons
@_root_.String
"copy_len"
(@_root_.List.cons
@_root_.String
"slice_end"
(@_root_.List.cons
@_root_.String
"slice_sentinel"
(@_root_.List.cons
@_root_.String
"slice_nonnull"
(@_root_.List.nil
@_root_.String)))))))
(@_root_.List.toArray
@_root_.Air2Lean.ConstProjection
(@_root_.List.nil
@_root_.Air2Lean.ConstProjection))
(@_root_.List.toArray
@_root_.Air2Lean.FnSig
(@_root_.List.nil
@_root_.Air2Lean.FnSig))
@_root_.Air2Lean.IoModel.std
"macos"
(@_root_.Option.some
@_root_.String
"[\"0.16.0\",\"aarch64-macos.13.0...15.6-none\",\"none\",\"apple_m1\",[\"aes\",\"aggressive_fma\",\"alternate_sextload_cvt_f32_pattern\",\"altnzcv\",\"am\",\"arith_bcc_fusion\",\"arith_cbz_fusion\",\"ccdp\",\"ccidx\",\"ccpp\",\"complxnum\",\"contextidr_el2\",\"crc\",\"disable_latency_sched_heuristic\",\"dit\",\"dotprod\",\"el2vmsa\",\"el3\",\"flagm\",\"fp16fml\",\"fp_armv8\",\"fptoint\",\"fullfp16\",\"fuse_address\",\"fuse_aes\",\"fuse_arith_logic\",\"fuse_crypto_eor\",\"fuse_csel\",\"fuse_literals\",\"jsconv\",\"lor\",\"lse\",\"lse2\",\"mpam\",\"neon\",\"nv\",\"pan\",\"pan_rwv\",\"pauth\",\"perfmon\",\"predres\",\"ras\",\"rcpc\",\"rcpc_immo\",\"rdm\",\"sb\",\"sel2\",\"sha2\",\"sha3\",\"specrestrict\",\"ssbs\",\"store_pair_suppress\",\"tlb_rmi\",\"tracev8_4\",\"uaops\",\"v8_1a\",\"v8_2a\",\"v8_3a\",\"v8_4a\",\"v8a\",\"vh\",\"zcm_fpr64\",\"zcm_gpr64\",\"zcz\",\"zcz_gp\"],\"ReleaseSafe\",\"stage2_llvm\",true,\"static\"]")
(@_root_.Option.none
(@_root_.Array
@_root_.String))
(@_root_.List.toArray
@_root_.String
(@_root_.List.nil
@_root_.String))
(@_root_.List.toArray
@_root_.Air2Lean.AbiCall
(@_root_.List.nil
@_root_.Air2Lean.AbiCall))
shared_6
(@_root_.Air2Lean.NameBlocks.mk
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))))

noncomputable def source_3 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
shared_0
"atomics.mpWriter"
(@_root_.List.toArray
@_root_.Nat
(@_root_.List.cons
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.List.nil
@_root_.Nat)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.arg
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.load
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 42)
(@_root_.instOfNat
(nat_lit 42))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.load
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.block
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"self")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"value")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 1)
(@_root_.instOfNat
(nat_lit 1)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"order")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.enumTag
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 3)
(@_root_.instOfNat
(nat_lit 3)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.atomicStore
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7))))
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 1)
(@_root_.instOfNat
(nat_lit 1))))
@_root_.Air2Lean.AtomicOrder.release))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
@_root_.Air2Lean.Val.void))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
(@_root_.Air2Lean.Op.ret
@_root_.Air2Lean.Val.void))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))))))))))
shared_24
shared_25
(@_root_.List.toArray
@_root_.Air2Lean.Global
(@_root_.List.nil
@_root_.Air2Lean.Global))
(@_root_.List.toArray
@_root_.Air2Lean.Identity.Record
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"atomics.mpWriter"
(@_root_.Option.some
@_root_.String
"root")
"atomics.mpWriter"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"builtin.AtomicOrder"
(@_root_.Option.some
@_root_.String
"std")
"builtin.AtomicOrder"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"atomics.MpCtx"
(@_root_.Option.some
@_root_.String
"root")
"atomics.MpCtx"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"atomic.Value(u32)"
(@_root_.Option.some
@_root_.String
"std")
"atomic.Value(u32)"
(@_root_.Option.none
@_root_.String))
(@_root_.List.nil
@_root_.Air2Lean.Identity.Record))))))
(@_root_.List.toArray
@_root_.Air2Lean.ExternDecl
(@_root_.List.nil
@_root_.Air2Lean.ExternDecl))
(@_root_.Option.none
@_root_.Air2Lean.ExportDecl)
(@_root_.List.toArray
@_root_.Nat
(@_root_.List.nil
@_root_.Nat))
(@_root_.List.toArray
@_root_.String
(@_root_.List.cons
@_root_.String
"for_len"
(@_root_.List.cons
@_root_.String
"copy_len"
(@_root_.List.cons
@_root_.String
"slice_end"
(@_root_.List.cons
@_root_.String
"slice_sentinel"
(@_root_.List.cons
@_root_.String
"slice_nonnull"
(@_root_.List.nil
@_root_.String)))))))
(@_root_.List.toArray
@_root_.Air2Lean.ConstProjection
(@_root_.List.nil
@_root_.Air2Lean.ConstProjection))
(@_root_.List.toArray
@_root_.Air2Lean.FnSig
(@_root_.List.nil
@_root_.Air2Lean.FnSig))
@_root_.Air2Lean.IoModel.std
"macos"
(@_root_.Option.some
@_root_.String
"[\"0.16.0\",\"aarch64-macos.13.0...15.6-none\",\"none\",\"apple_m1\",[\"aes\",\"aggressive_fma\",\"alternate_sextload_cvt_f32_pattern\",\"altnzcv\",\"am\",\"arith_bcc_fusion\",\"arith_cbz_fusion\",\"ccdp\",\"ccidx\",\"ccpp\",\"complxnum\",\"contextidr_el2\",\"crc\",\"disable_latency_sched_heuristic\",\"dit\",\"dotprod\",\"el2vmsa\",\"el3\",\"flagm\",\"fp16fml\",\"fp_armv8\",\"fptoint\",\"fullfp16\",\"fuse_address\",\"fuse_aes\",\"fuse_arith_logic\",\"fuse_crypto_eor\",\"fuse_csel\",\"fuse_literals\",\"jsconv\",\"lor\",\"lse\",\"lse2\",\"mpam\",\"neon\",\"nv\",\"pan\",\"pan_rwv\",\"pauth\",\"perfmon\",\"predres\",\"ras\",\"rcpc\",\"rcpc_immo\",\"rdm\",\"sb\",\"sel2\",\"sha2\",\"sha3\",\"specrestrict\",\"ssbs\",\"store_pair_suppress\",\"tlb_rmi\",\"tracev8_4\",\"uaops\",\"v8_1a\",\"v8_2a\",\"v8_3a\",\"v8_4a\",\"v8a\",\"vh\",\"zcm_fpr64\",\"zcm_gpr64\",\"zcz\",\"zcz_gp\"],\"ReleaseSafe\",\"stage2_llvm\",true,\"static\"]")
(@_root_.Option.none
(@_root_.Array
@_root_.String))
(@_root_.List.toArray
@_root_.String
(@_root_.List.nil
@_root_.String))
(@_root_.List.toArray
@_root_.Air2Lean.AbiCall
(@_root_.List.nil
@_root_.Air2Lean.AbiCall))
shared_6
(@_root_.Air2Lean.NameBlocks.mk
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))))

noncomputable def source_4 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
shared_0
"atomics.mpWriterRelaxed"
(@_root_.List.toArray
@_root_.Nat
(@_root_.List.cons
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.List.nil
@_root_.Nat)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.arg
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.load
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 42)
(@_root_.instOfNat
(nat_lit 42))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.load
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.block
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"self")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"value")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 1)
(@_root_.instOfNat
(nat_lit 1)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"order")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.enumTag
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 1)
(@_root_.instOfNat
(nat_lit 1)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.atomicStore
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7))))
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 1)
(@_root_.instOfNat
(nat_lit 1))))
@_root_.Air2Lean.AtomicOrder.monotonic))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
@_root_.Air2Lean.Val.void))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
(@_root_.Air2Lean.Op.ret
@_root_.Air2Lean.Val.void))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))))))))))
shared_24
shared_25
(@_root_.List.toArray
@_root_.Air2Lean.Global
(@_root_.List.nil
@_root_.Air2Lean.Global))
(@_root_.List.toArray
@_root_.Air2Lean.Identity.Record
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"atomics.mpWriterRelaxed"
(@_root_.Option.some
@_root_.String
"root")
"atomics.mpWriterRelaxed"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"builtin.AtomicOrder"
(@_root_.Option.some
@_root_.String
"std")
"builtin.AtomicOrder"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"atomics.MpCtx"
(@_root_.Option.some
@_root_.String
"root")
"atomics.MpCtx"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"atomic.Value(u32)"
(@_root_.Option.some
@_root_.String
"std")
"atomic.Value(u32)"
(@_root_.Option.none
@_root_.String))
(@_root_.List.nil
@_root_.Air2Lean.Identity.Record))))))
(@_root_.List.toArray
@_root_.Air2Lean.ExternDecl
(@_root_.List.nil
@_root_.Air2Lean.ExternDecl))
(@_root_.Option.none
@_root_.Air2Lean.ExportDecl)
(@_root_.List.toArray
@_root_.Nat
(@_root_.List.nil
@_root_.Nat))
(@_root_.List.toArray
@_root_.String
(@_root_.List.cons
@_root_.String
"for_len"
(@_root_.List.cons
@_root_.String
"copy_len"
(@_root_.List.cons
@_root_.String
"slice_end"
(@_root_.List.cons
@_root_.String
"slice_sentinel"
(@_root_.List.cons
@_root_.String
"slice_nonnull"
(@_root_.List.nil
@_root_.String)))))))
(@_root_.List.toArray
@_root_.Air2Lean.ConstProjection
(@_root_.List.nil
@_root_.Air2Lean.ConstProjection))
(@_root_.List.toArray
@_root_.Air2Lean.FnSig
(@_root_.List.nil
@_root_.Air2Lean.FnSig))
@_root_.Air2Lean.IoModel.std
"macos"
(@_root_.Option.some
@_root_.String
"[\"0.16.0\",\"aarch64-macos.13.0...15.6-none\",\"none\",\"apple_m1\",[\"aes\",\"aggressive_fma\",\"alternate_sextload_cvt_f32_pattern\",\"altnzcv\",\"am\",\"arith_bcc_fusion\",\"arith_cbz_fusion\",\"ccdp\",\"ccidx\",\"ccpp\",\"complxnum\",\"contextidr_el2\",\"crc\",\"disable_latency_sched_heuristic\",\"dit\",\"dotprod\",\"el2vmsa\",\"el3\",\"flagm\",\"fp16fml\",\"fp_armv8\",\"fptoint\",\"fullfp16\",\"fuse_address\",\"fuse_aes\",\"fuse_arith_logic\",\"fuse_crypto_eor\",\"fuse_csel\",\"fuse_literals\",\"jsconv\",\"lor\",\"lse\",\"lse2\",\"mpam\",\"neon\",\"nv\",\"pan\",\"pan_rwv\",\"pauth\",\"perfmon\",\"predres\",\"ras\",\"rcpc\",\"rcpc_immo\",\"rdm\",\"sb\",\"sel2\",\"sha2\",\"sha3\",\"specrestrict\",\"ssbs\",\"store_pair_suppress\",\"tlb_rmi\",\"tracev8_4\",\"uaops\",\"v8_1a\",\"v8_2a\",\"v8_3a\",\"v8_4a\",\"v8a\",\"vh\",\"zcm_fpr64\",\"zcm_gpr64\",\"zcz\",\"zcz_gp\"],\"ReleaseSafe\",\"stage2_llvm\",true,\"static\"]")
(@_root_.Option.none
(@_root_.Array
@_root_.String))
(@_root_.List.toArray
@_root_.String
(@_root_.List.nil
@_root_.String))
(@_root_.List.toArray
@_root_.Air2Lean.AbiCall
(@_root_.List.nil
@_root_.Air2Lean.AbiCall))
shared_6
(@_root_.Air2Lean.NameBlocks.mk
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))))

noncomputable def source_5 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
shared_0
"atomics.push"
(@_root_.List.toArray
@_root_.Nat
(@_root_.List.cons
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.List.nil
@_root_.Nat)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.arg
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 47)
(@_root_.instOfNatNat
(nat_lit 47)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
@_root_.Air2Lean.Op.alloc)
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 48)
(@_root_.instOfNatNat
(nat_lit 48)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 49)
(@_root_.instOfNatNat
(nat_lit 49)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.Air2Lean.Op.load
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 50)
(@_root_.instOfNatNat
(nat_lit 50)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.bitcast
@_root_.Bool.false
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 51)
(@_root_.instOfNatNat
(nat_lit 51)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.Air2Lean.Op.block
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 52)
(@_root_.instOfNatNat
(nat_lit 52)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"self")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 53)
(@_root_.instOfNatNat
(nat_lit 53)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"order")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.enumTag
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 1)
(@_root_.instOfNat
(nat_lit 1)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 54)
(@_root_.instOfNatNat
(nat_lit 54)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.Air2Lean.Op.atomicLoad
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7))))
@_root_.Air2Lean.AtomicOrder.monotonic))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 55)
(@_root_.instOfNatNat
(nat_lit 55)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 56)
(@_root_.instOfNatNat
(nat_lit 56)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"h")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.block
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14)))
(@_root_.Air2Lean.Op.loop
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 57)
(@_root_.instOfNatNat
(nat_lit 57)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 58)
(@_root_.instOfNatNat
(nat_lit 58)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 59)
(@_root_.instOfNatNat
(nat_lit 59)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.Air2Lean.Op.load
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 60)
(@_root_.instOfNatNat
(nat_lit 60)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.Air2Lean.Op.load
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 61)
(@_root_.instOfNatNat
(nat_lit 61)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16)))
(@_root_.Air2Lean.Op.intCast
@_root_.Bool.false
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17)))
(@_root_.Air2Lean.Op.cmp
@_root_.Air2Lean.CmpOp.lt
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18))))
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 3)
(@_root_.instOfNat
(nat_lit 3))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 20)
(@_root_.instOfNatNat
(nat_lit 20)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.block
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 21)
(@_root_.instOfNatNat
(nat_lit 21)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14)))
(@_root_.Air2Lean.Op.condBr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19))))
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 22)
(@_root_.instOfNatNat
(nat_lit 22)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 20)
(@_root_.instOfNatNat
(nat_lit 20)))
@_root_.Air2Lean.Val.void))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 23)
(@_root_.instOfNatNat
(nat_lit 23)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"debug.FullPanic((function 'defaultPanic')).outOfBounds"
@_root_.Bool.true
(@_root_.Option.none
@_root_.String))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 3)
(@_root_.instOfNat
(nat_lit 3))))
(@_root_.List.nil
@_root_.Air2Lean.Val))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 24)
(@_root_.instOfNatNat
(nat_lit 24)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14)))
@_root_.Air2Lean.Op.unreach)
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 25)
(@_root_.instOfNatNat
(nat_lit 25)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.Air2Lean.Op.elemPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15))))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 26)
(@_root_.instOfNatNat
(nat_lit 26)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.Air2Lean.Op.load
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 27)
(@_root_.instOfNatNat
(nat_lit 27)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 25)
(@_root_.instOfNatNat
(nat_lit 25))))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 26)
(@_root_.instOfNatNat
(nat_lit 26))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 62)
(@_root_.instOfNatNat
(nat_lit 62)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 28)
(@_root_.instOfNatNat
(nat_lit 28)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.Air2Lean.Op.block
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 63)
(@_root_.instOfNatNat
(nat_lit 63)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 29)
(@_root_.instOfNatNat
(nat_lit 29)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 64)
(@_root_.instOfNatNat
(nat_lit 64)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 30)
(@_root_.instOfNatNat
(nat_lit 30)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.Air2Lean.Op.load
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 29)
(@_root_.instOfNatNat
(nat_lit 29))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 31)
(@_root_.instOfNatNat
(nat_lit 31)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 30)
(@_root_.instOfNatNat
(nat_lit 30))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 65)
(@_root_.instOfNatNat
(nat_lit 65)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 32)
(@_root_.instOfNatNat
(nat_lit 32)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.Air2Lean.Op.load
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 66)
(@_root_.instOfNatNat
(nat_lit 66)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 33)
(@_root_.instOfNatNat
(nat_lit 33)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 34)
(@_root_.instOfNatNat
(nat_lit 34)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.Air2Lean.Op.load
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 33)
(@_root_.instOfNatNat
(nat_lit 33))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 67)
(@_root_.instOfNatNat
(nat_lit 67)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 35)
(@_root_.instOfNatNat
(nat_lit 35)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19)))
(@_root_.Air2Lean.Op.block
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 68)
(@_root_.instOfNatNat
(nat_lit 68)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"self")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 31)
(@_root_.instOfNatNat
(nat_lit 31)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 69)
(@_root_.instOfNatNat
(nat_lit 69)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"expected_value")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 32)
(@_root_.instOfNatNat
(nat_lit 32)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 70)
(@_root_.instOfNatNat
(nat_lit 70)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"new_value")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 34)
(@_root_.instOfNatNat
(nat_lit 34)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 71)
(@_root_.instOfNatNat
(nat_lit 71)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"success_order")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.enumTag
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 3)
(@_root_.instOfNat
(nat_lit 3)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 72)
(@_root_.instOfNatNat
(nat_lit 72)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"fail_order")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.enumTag
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 1)
(@_root_.instOfNat
(nat_lit 1)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 73)
(@_root_.instOfNatNat
(nat_lit 73)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 36)
(@_root_.instOfNatNat
(nat_lit 36)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 31)
(@_root_.instOfNatNat
(nat_lit 31))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 37)
(@_root_.instOfNatNat
(nat_lit 37)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19)))
(@_root_.Air2Lean.Op.cmpxchg
@_root_.Bool.true
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 36)
(@_root_.instOfNatNat
(nat_lit 36))))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 32)
(@_root_.instOfNatNat
(nat_lit 32))))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 34)
(@_root_.instOfNatNat
(nat_lit 34))))
@_root_.Air2Lean.AtomicOrder.release
@_root_.Air2Lean.AtomicOrder.monotonic))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 74)
(@_root_.instOfNatNat
(nat_lit 74)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 38)
(@_root_.instOfNatNat
(nat_lit 38)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 35)
(@_root_.instOfNatNat
(nat_lit 35)))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 37)
(@_root_.instOfNatNat
(nat_lit 37))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))))))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 39)
(@_root_.instOfNatNat
(nat_lit 39)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17)))
(@_root_.Air2Lean.Op.isNonNull
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 35)
(@_root_.instOfNatNat
(nat_lit 35))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 40)
(@_root_.instOfNatNat
(nat_lit 40)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14)))
(@_root_.Air2Lean.Op.condBr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 39)
(@_root_.instOfNatNat
(nat_lit 39))))
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 41)
(@_root_.instOfNatNat
(nat_lit 41)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.Air2Lean.Op.optPayload
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 35)
(@_root_.instOfNatNat
(nat_lit 35))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 42)
(@_root_.instOfNatNat
(nat_lit 42)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 28)
(@_root_.instOfNatNat
(nat_lit 28)))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 41)
(@_root_.instOfNatNat
(nat_lit 41))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 43)
(@_root_.instOfNatNat
(nat_lit 43)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
@_root_.Air2Lean.Val.void))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))))))))))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 44)
(@_root_.instOfNatNat
(nat_lit 44)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 28)
(@_root_.instOfNatNat
(nat_lit 28))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 75)
(@_root_.instOfNatNat
(nat_lit 75)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 76)
(@_root_.instOfNatNat
(nat_lit 76)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.none
@_root_.String)
(@_root_.Option.none
@_root_.Air2Lean.Val)))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 45)
(@_root_.instOfNatNat
(nat_lit 45)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14)))
(@_root_.Air2Lean.Op.repeat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12)))))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))))))))))))))))))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 46)
(@_root_.instOfNatNat
(nat_lit 46)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14)))
(@_root_.Air2Lean.Op.ret
@_root_.Air2Lean.Val.void))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Ty
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 22)
(@_root_.instOfNatNat
(nat_lit 22))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.void
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 23)
(@_root_.instOfNatNat
(nat_lit 23))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 24)
(@_root_.instOfNatNat
(nat_lit 24))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 24)
(@_root_.instOfNatNat
(nat_lit 24))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.int
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 32)
(@_root_.instOfNatNat
(nat_lit 32))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.enum
"builtin.AtomicOrder"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 25)
(@_root_.instOfNatNat
(nat_lit 25)))
@_root_.Bool.true
shared_8)
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.noreturn
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 26)
(@_root_.instOfNatNat
(nat_lit 26))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.int
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 64)
(@_root_.instOfNatNat
(nat_lit 64))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.bool
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn (usize, usize) noreturn")
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.optional
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.struct
"atomics.PushCtx"
"auto"
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"s"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"node"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat))))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.struct
"atomics.Stack"
"auto"
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"head"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 24)
(@_root_.instOfNatNat
(nat_lit 24))))
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"next"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 26)
(@_root_.instOfNatNat
(nat_lit 26))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat))))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.struct
"atomic.Value(u32)"
"extern"
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"raw"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.int
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.array
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
@_root_.Bool.false)
(@_root_.List.nil
@_root_.Air2Lean.Ty)))))))))))))))))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Layout
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_3
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_4
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_4
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_4
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_4
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_1
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_18
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_4
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_4
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_15
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_18
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_19
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_26
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_2
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_18
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_27
(@_root_.List.nil
@_root_.Air2Lean.Layout)))))))))))))))))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Global
(@_root_.List.nil
@_root_.Air2Lean.Global))
(@_root_.List.toArray
@_root_.Air2Lean.Identity.Record
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"atomics.push"
(@_root_.Option.some
@_root_.String
"root")
"atomics.push"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"builtin.AtomicOrder"
(@_root_.Option.some
@_root_.String
"std")
"builtin.AtomicOrder"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"atomics.PushCtx"
(@_root_.Option.some
@_root_.String
"root")
"atomics.PushCtx"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"atomics.Stack"
(@_root_.Option.some
@_root_.String
"root")
"atomics.Stack"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"atomic.Value(u32)"
(@_root_.Option.some
@_root_.String
"std")
"atomic.Value(u32)"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"debug.FullPanic((function 'defaultPanic')).outOfBounds"
(@_root_.Option.some
@_root_.String
"std")
"debug.FullPanic((function 'defaultPanic')).outOfBounds"
(@_root_.Option.none
@_root_.String))
(@_root_.List.nil
@_root_.Air2Lean.Identity.Record))))))))
(@_root_.List.toArray
@_root_.Air2Lean.ExternDecl
(@_root_.List.nil
@_root_.Air2Lean.ExternDecl))
(@_root_.Option.none
@_root_.Air2Lean.ExportDecl)
(@_root_.List.toArray
@_root_.Nat
(@_root_.List.nil
@_root_.Nat))
(@_root_.List.toArray
@_root_.String
(@_root_.List.cons
@_root_.String
"for_len"
(@_root_.List.cons
@_root_.String
"copy_len"
(@_root_.List.cons
@_root_.String
"slice_end"
(@_root_.List.cons
@_root_.String
"slice_sentinel"
(@_root_.List.cons
@_root_.String
"slice_nonnull"
(@_root_.List.nil
@_root_.String)))))))
(@_root_.List.toArray
@_root_.Air2Lean.ConstProjection
(@_root_.List.nil
@_root_.Air2Lean.ConstProjection))
(@_root_.List.toArray
@_root_.Air2Lean.FnSig
(@_root_.List.nil
@_root_.Air2Lean.FnSig))
@_root_.Air2Lean.IoModel.std
"macos"
(@_root_.Option.some
@_root_.String
"[\"0.16.0\",\"aarch64-macos.13.0...15.6-none\",\"none\",\"apple_m1\",[\"aes\",\"aggressive_fma\",\"alternate_sextload_cvt_f32_pattern\",\"altnzcv\",\"am\",\"arith_bcc_fusion\",\"arith_cbz_fusion\",\"ccdp\",\"ccidx\",\"ccpp\",\"complxnum\",\"contextidr_el2\",\"crc\",\"disable_latency_sched_heuristic\",\"dit\",\"dotprod\",\"el2vmsa\",\"el3\",\"flagm\",\"fp16fml\",\"fp_armv8\",\"fptoint\",\"fullfp16\",\"fuse_address\",\"fuse_aes\",\"fuse_arith_logic\",\"fuse_crypto_eor\",\"fuse_csel\",\"fuse_literals\",\"jsconv\",\"lor\",\"lse\",\"lse2\",\"mpam\",\"neon\",\"nv\",\"pan\",\"pan_rwv\",\"pauth\",\"perfmon\",\"predres\",\"ras\",\"rcpc\",\"rcpc_immo\",\"rdm\",\"sb\",\"sel2\",\"sha2\",\"sha3\",\"specrestrict\",\"ssbs\",\"store_pair_suppress\",\"tlb_rmi\",\"tracev8_4\",\"uaops\",\"v8_1a\",\"v8_2a\",\"v8_3a\",\"v8_4a\",\"v8a\",\"vh\",\"zcm_fpr64\",\"zcm_gpr64\",\"zcz\",\"zcz_gp\"],\"ReleaseSafe\",\"stage2_llvm\",true,\"static\"]")
(@_root_.Option.none
(@_root_.Array
@_root_.String))
(@_root_.List.toArray
@_root_.String
(@_root_.List.nil
@_root_.String))
(@_root_.List.toArray
@_root_.Air2Lean.AbiCall
(@_root_.List.nil
@_root_.Air2Lean.AbiCall))
shared_6
(@_root_.Air2Lean.NameBlocks.mk
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))))

noncomputable def source_6 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
shared_0
"atomics.sb"
(@_root_.List.toArray
@_root_.Nat
(@_root_.List.cons
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.List.nil
@_root_.Nat)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.arg
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.load
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 20)
(@_root_.instOfNatNat
(nat_lit 20)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.block
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 21)
(@_root_.instOfNatNat
(nat_lit 21)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"self")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 22)
(@_root_.instOfNatNat
(nat_lit 22)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"value")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 1)
(@_root_.instOfNat
(nat_lit 1)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 23)
(@_root_.instOfNatNat
(nat_lit 23)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"order")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.enumTag
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 1)
(@_root_.instOfNat
(nat_lit 1)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 24)
(@_root_.instOfNatNat
(nat_lit 24)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.atomicStore
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 1)
(@_root_.instOfNat
(nat_lit 1))))
@_root_.Air2Lean.AtomicOrder.monotonic))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
@_root_.Air2Lean.Val.void))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 25)
(@_root_.instOfNatNat
(nat_lit 25)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.Air2Lean.Op.load
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 26)
(@_root_.instOfNatNat
(nat_lit 26)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 27)
(@_root_.instOfNatNat
(nat_lit 27)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.load
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12)))
(@_root_.Air2Lean.Op.bitcast
@_root_.Bool.false
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 28)
(@_root_.instOfNatNat
(nat_lit 28)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.Air2Lean.Op.block
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 29)
(@_root_.instOfNatNat
(nat_lit 29)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"self")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 30)
(@_root_.instOfNatNat
(nat_lit 30)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"order")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.enumTag
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 1)
(@_root_.instOfNat
(nat_lit 1)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 31)
(@_root_.instOfNatNat
(nat_lit 31)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.Air2Lean.Op.atomicLoad
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13))))
@_root_.Air2Lean.AtomicOrder.monotonic))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 32)
(@_root_.instOfNatNat
(nat_lit 32)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12)))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8))))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.Air2Lean.Op.ret
@_root_.Air2Lean.Val.void))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Ty
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.void
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.int
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 32)
(@_root_.instOfNatNat
(nat_lit 32))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.enum
"builtin.AtomicOrder"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18)))
@_root_.Bool.true
shared_8)
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.noreturn
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.struct
"atomics.SbCtx"
"auto"
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"mine"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5))))
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"other"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5))))
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"out"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
shared_23
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.int
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3))))
(@_root_.List.nil
@_root_.Air2Lean.Ty)))))))))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Layout
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_3
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_4
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_1
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_18
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_4
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_4
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_4
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_28
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_2
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_18
(@_root_.List.nil
@_root_.Air2Lean.Layout)))))))))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Global
(@_root_.List.nil
@_root_.Air2Lean.Global))
(@_root_.List.toArray
@_root_.Air2Lean.Identity.Record
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"atomics.sb"
(@_root_.Option.some
@_root_.String
"root")
"atomics.sb"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"builtin.AtomicOrder"
(@_root_.Option.some
@_root_.String
"std")
"builtin.AtomicOrder"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"atomics.SbCtx"
(@_root_.Option.some
@_root_.String
"root")
"atomics.SbCtx"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"atomic.Value(u32)"
(@_root_.Option.some
@_root_.String
"std")
"atomic.Value(u32)"
(@_root_.Option.none
@_root_.String))
(@_root_.List.nil
@_root_.Air2Lean.Identity.Record))))))
(@_root_.List.toArray
@_root_.Air2Lean.ExternDecl
(@_root_.List.nil
@_root_.Air2Lean.ExternDecl))
(@_root_.Option.none
@_root_.Air2Lean.ExportDecl)
(@_root_.List.toArray
@_root_.Nat
(@_root_.List.nil
@_root_.Nat))
(@_root_.List.toArray
@_root_.String
(@_root_.List.cons
@_root_.String
"for_len"
(@_root_.List.cons
@_root_.String
"copy_len"
(@_root_.List.cons
@_root_.String
"slice_end"
(@_root_.List.cons
@_root_.String
"slice_sentinel"
(@_root_.List.cons
@_root_.String
"slice_nonnull"
(@_root_.List.nil
@_root_.String)))))))
(@_root_.List.toArray
@_root_.Air2Lean.ConstProjection
(@_root_.List.nil
@_root_.Air2Lean.ConstProjection))
(@_root_.List.toArray
@_root_.Air2Lean.FnSig
(@_root_.List.nil
@_root_.Air2Lean.FnSig))
@_root_.Air2Lean.IoModel.std
"macos"
(@_root_.Option.some
@_root_.String
"[\"0.16.0\",\"aarch64-macos.13.0...15.6-none\",\"none\",\"apple_m1\",[\"aes\",\"aggressive_fma\",\"alternate_sextload_cvt_f32_pattern\",\"altnzcv\",\"am\",\"arith_bcc_fusion\",\"arith_cbz_fusion\",\"ccdp\",\"ccidx\",\"ccpp\",\"complxnum\",\"contextidr_el2\",\"crc\",\"disable_latency_sched_heuristic\",\"dit\",\"dotprod\",\"el2vmsa\",\"el3\",\"flagm\",\"fp16fml\",\"fp_armv8\",\"fptoint\",\"fullfp16\",\"fuse_address\",\"fuse_aes\",\"fuse_arith_logic\",\"fuse_crypto_eor\",\"fuse_csel\",\"fuse_literals\",\"jsconv\",\"lor\",\"lse\",\"lse2\",\"mpam\",\"neon\",\"nv\",\"pan\",\"pan_rwv\",\"pauth\",\"perfmon\",\"predres\",\"ras\",\"rcpc\",\"rcpc_immo\",\"rdm\",\"sb\",\"sel2\",\"sha2\",\"sha3\",\"specrestrict\",\"ssbs\",\"store_pair_suppress\",\"tlb_rmi\",\"tracev8_4\",\"uaops\",\"v8_1a\",\"v8_2a\",\"v8_3a\",\"v8_4a\",\"v8a\",\"vh\",\"zcm_fpr64\",\"zcm_gpr64\",\"zcz\",\"zcz_gp\"],\"ReleaseSafe\",\"stage2_llvm\",true,\"static\"]")
(@_root_.Option.none
(@_root_.Array
@_root_.String))
(@_root_.List.toArray
@_root_.String
(@_root_.List.nil
@_root_.String))
(@_root_.List.toArray
@_root_.Air2Lean.AbiCall
(@_root_.List.nil
@_root_.Air2Lean.AbiCall))
shared_6
(@_root_.Air2Lean.NameBlocks.mk
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))))

noncomputable def source_7 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
shared_0
"atomics.sbRelaxed"
(@_root_.List.toArray
@_root_.Nat
(@_root_.List.nil
@_root_.Nat))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 47)
(@_root_.instOfNatNat
(nat_lit 47)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
@_root_.Air2Lean.Op.alloc)
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 48)
(@_root_.instOfNatNat
(nat_lit 48)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"atomic.Value(u32).init"
@_root_.Bool.false
(@_root_.Option.none
@_root_.String))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 0)
(@_root_.instOfNat
(nat_lit 0))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 49)
(@_root_.instOfNatNat
(nat_lit 49)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"x")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 50)
(@_root_.instOfNatNat
(nat_lit 50)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
@_root_.Air2Lean.Op.alloc)
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 51)
(@_root_.instOfNatNat
(nat_lit 51)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"atomic.Value(u32).init"
@_root_.Bool.false
(@_root_.Option.none
@_root_.String))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 0)
(@_root_.instOfNat
(nat_lit 0))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3))))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 52)
(@_root_.instOfNatNat
(nat_lit 52)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"y")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 53)
(@_root_.instOfNatNat
(nat_lit 53)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
@_root_.Air2Lean.Op.alloc)
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 0)
(@_root_.instOfNat
(nat_lit 0))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 54)
(@_root_.instOfNatNat
(nat_lit 54)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"r1")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 55)
(@_root_.instOfNatNat
(nat_lit 55)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
@_root_.Air2Lean.Op.alloc)
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8))))
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 0)
(@_root_.instOfNat
(nat_lit 0))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 56)
(@_root_.instOfNatNat
(nat_lit 56)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"r2")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 57)
(@_root_.instOfNatNat
(nat_lit 57)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
@_root_.Air2Lean.Op.alloc)
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11))))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13))))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15))))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 58)
(@_root_.instOfNatNat
(nat_lit 58)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"c1")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 59)
(@_root_.instOfNatNat
(nat_lit 59)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
@_root_.Air2Lean.Op.alloc)
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18))))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 20)
(@_root_.instOfNatNat
(nat_lit 20)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 21)
(@_root_.instOfNatNat
(nat_lit 21)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 20)
(@_root_.instOfNatNat
(nat_lit 20))))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 22)
(@_root_.instOfNatNat
(nat_lit 22)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 23)
(@_root_.instOfNatNat
(nat_lit 23)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 22)
(@_root_.instOfNatNat
(nat_lit 22))))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 60)
(@_root_.instOfNatNat
(nat_lit 60)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"c2")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 61)
(@_root_.instOfNatNat
(nat_lit 61)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 24)
(@_root_.instOfNatNat
(nat_lit 24)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.Air2Lean.Op.aggregateInit
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 62)
(@_root_.instOfNatNat
(nat_lit 62)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 25)
(@_root_.instOfNatNat
(nat_lit 25)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"Thread.spawn__anon_f596b82cf015"
@_root_.Bool.false
(@_root_.Option.some
@_root_.String
"atomics.sb"))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.agg
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13)))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 16777216)
(@_root_.instOfNat
(nat_lit 16777216))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.optNull
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 24)
(@_root_.instOfNatNat
(nat_lit 24))))
(@_root_.List.nil
@_root_.Air2Lean.Val))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 26)
(@_root_.instOfNatNat
(nat_lit 26)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16)))
(@_root_.Air2Lean.Op.try
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 25)
(@_root_.instOfNatNat
(nat_lit 25))))
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 27)
(@_root_.instOfNatNat
(nat_lit 27)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17)))
(@_root_.Air2Lean.Op.errCode
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 25)
(@_root_.instOfNatNat
(nat_lit 25))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 63)
(@_root_.instOfNatNat
(nat_lit 63)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 28)
(@_root_.instOfNatNat
(nat_lit 28)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18)))
(@_root_.Air2Lean.Op.bitcast
@_root_.Bool.false
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 27)
(@_root_.instOfNatNat
(nat_lit 27))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 29)
(@_root_.instOfNatNat
(nat_lit 29)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.wrapErr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 28)
(@_root_.instOfNatNat
(nat_lit 28))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 30)
(@_root_.instOfNatNat
(nat_lit 30)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 29)
(@_root_.instOfNatNat
(nat_lit 29))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 64)
(@_root_.instOfNatNat
(nat_lit 64)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"h1")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 26)
(@_root_.instOfNatNat
(nat_lit 26)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 65)
(@_root_.instOfNatNat
(nat_lit 65)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 31)
(@_root_.instOfNatNat
(nat_lit 31)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.Air2Lean.Op.aggregateInit
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 66)
(@_root_.instOfNatNat
(nat_lit 66)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 32)
(@_root_.instOfNatNat
(nat_lit 32)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"Thread.spawn__anon_f596b82cf015"
@_root_.Bool.false
(@_root_.Option.some
@_root_.String
"atomics.sb"))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.agg
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13)))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 16777216)
(@_root_.instOfNat
(nat_lit 16777216))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.optNull
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 31)
(@_root_.instOfNatNat
(nat_lit 31))))
(@_root_.List.nil
@_root_.Air2Lean.Val))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 33)
(@_root_.instOfNatNat
(nat_lit 33)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16)))
(@_root_.Air2Lean.Op.try
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 32)
(@_root_.instOfNatNat
(nat_lit 32))))
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 34)
(@_root_.instOfNatNat
(nat_lit 34)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17)))
(@_root_.Air2Lean.Op.errCode
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 32)
(@_root_.instOfNatNat
(nat_lit 32))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 67)
(@_root_.instOfNatNat
(nat_lit 67)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 68)
(@_root_.instOfNatNat
(nat_lit 68)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 35)
(@_root_.instOfNatNat
(nat_lit 35)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"Thread.join"
@_root_.Bool.false
(@_root_.Option.none
@_root_.String))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 26)
(@_root_.instOfNatNat
(nat_lit 26))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 69)
(@_root_.instOfNatNat
(nat_lit 69)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 36)
(@_root_.instOfNatNat
(nat_lit 36)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18)))
(@_root_.Air2Lean.Op.bitcast
@_root_.Bool.false
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 34)
(@_root_.instOfNatNat
(nat_lit 34))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 37)
(@_root_.instOfNatNat
(nat_lit 37)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.wrapErr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 36)
(@_root_.instOfNatNat
(nat_lit 36))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 38)
(@_root_.instOfNatNat
(nat_lit 38)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 37)
(@_root_.instOfNatNat
(nat_lit 37))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 70)
(@_root_.instOfNatNat
(nat_lit 70)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"h2")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 33)
(@_root_.instOfNatNat
(nat_lit 33)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 71)
(@_root_.instOfNatNat
(nat_lit 71)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 72)
(@_root_.instOfNatNat
(nat_lit 72)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 39)
(@_root_.instOfNatNat
(nat_lit 39)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"Thread.join"
@_root_.Bool.false
(@_root_.Option.none
@_root_.String))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 26)
(@_root_.instOfNatNat
(nat_lit 26))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 73)
(@_root_.instOfNatNat
(nat_lit 73)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 74)
(@_root_.instOfNatNat
(nat_lit 74)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 40)
(@_root_.instOfNatNat
(nat_lit 40)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"Thread.join"
@_root_.Bool.false
(@_root_.Option.none
@_root_.String))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 33)
(@_root_.instOfNatNat
(nat_lit 33))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 75)
(@_root_.instOfNatNat
(nat_lit 75)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 41)
(@_root_.instOfNatNat
(nat_lit 41)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.load
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 42)
(@_root_.instOfNatNat
(nat_lit 42)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.load
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 76)
(@_root_.instOfNatNat
(nat_lit 76)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 43)
(@_root_.instOfNatNat
(nat_lit 43)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.shift
@_root_.Air2Lean.ShiftOp.shl
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 42)
(@_root_.instOfNatNat
(nat_lit 42))))
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 23)
(@_root_.instOfNatNat
(nat_lit 23)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 1)
(@_root_.instOfNat
(nat_lit 1))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 44)
(@_root_.instOfNatNat
(nat_lit 44)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.bit
@_root_.Air2Lean.BitOp.or
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 41)
(@_root_.instOfNatNat
(nat_lit 41))))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 43)
(@_root_.instOfNatNat
(nat_lit 43))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 77)
(@_root_.instOfNatNat
(nat_lit 77)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 45)
(@_root_.instOfNatNat
(nat_lit 45)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.wrapErrPayload
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 44)
(@_root_.instOfNatNat
(nat_lit 44))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 46)
(@_root_.instOfNatNat
(nat_lit 46)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 45)
(@_root_.instOfNatNat
(nat_lit 45))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Ty
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.errorUnion
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.void
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
shared_29
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn (u32) atomic.Value(u32)")
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.int
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 32)
(@_root_.instOfNatNat
(nat_lit 32))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 24)
(@_root_.instOfNatNat
(nat_lit 24))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.tuple
(@_root_.List.toArray
@_root_.Nat
(@_root_.List.cons
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.List.nil
@_root_.Nat))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.errorUnion
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn (Thread.SpawnConfig, struct { *atomics.SbCtx }) error{LockedMemoryLimitExceeded,OutOfMemory,SystemResources,ThreadQuotaExceeded,Unexpected}!Thread")
(@_root_.List.cons
@_root_.Air2Lean.Ty
shared_7
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.int
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 64)
(@_root_.instOfNatNat
(nat_lit 64))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.optional
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 25)
(@_root_.instOfNatNat
(nat_lit 25))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.thread
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.errorSet
(@_root_.Option.some
(@_root_.Array
@_root_.String)
(@_root_.List.toArray
@_root_.String
(@_root_.List.cons
@_root_.String
"LockedMemoryLimitExceeded"
(@_root_.List.cons
@_root_.String
"OutOfMemory"
(@_root_.List.cons
@_root_.String
"SystemResources"
(@_root_.List.cons
@_root_.String
"ThreadQuotaExceeded"
(@_root_.List.cons
@_root_.String
"Unexpected"
(@_root_.List.nil
@_root_.String)))))))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.errorSet
(@_root_.Option.some
(@_root_.Array
@_root_.String)
(@_root_.List.toArray
@_root_.String
(@_root_.List.cons
@_root_.String
"LockedMemoryLimitExceeded"
(@_root_.List.cons
@_root_.String
"OutOfMemory"
(@_root_.List.cons
@_root_.String
"SystemResources"
(@_root_.List.cons
@_root_.String
"ThreadQuotaExceeded"
(@_root_.List.cons
@_root_.String
"Unexpected"
(@_root_.List.nil
@_root_.String)))))))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.noreturn
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn (Thread) void")
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.int
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.struct
"atomics.SbCtx"
"auto"
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"mine"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"other"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"out"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.struct
"mem.Allocator"
"auto"
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"ptr"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 27)
(@_root_.instOfNatNat
(nat_lit 27))))
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"vtable"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 28)
(@_root_.instOfNatNat
(nat_lit 28))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat))))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.struct
"Thread.PosixThreadImpl"
"auto"
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"handle"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 29)
(@_root_.instOfNatNat
(nat_lit 29))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 30)
(@_root_.instOfNatNat
(nat_lit 30))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 31)
(@_root_.instOfNatNat
(nat_lit 31))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 32)
(@_root_.instOfNatNat
(nat_lit 32))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.opaque
"anyopaque")
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.struct
"mem.Allocator.VTable"
"auto"
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"alloc"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 33)
(@_root_.instOfNatNat
(nat_lit 33))))
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"resize"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 34)
(@_root_.instOfNatNat
(nat_lit 34))))
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"remap"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 35)
(@_root_.instOfNatNat
(nat_lit 35))))
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"free"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 36)
(@_root_.instOfNatNat
(nat_lit 36))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat))))))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.opaque
"c.pthread_t__opaque_1")
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 37)
(@_root_.instOfNatNat
(nat_lit 37))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 38)
(@_root_.instOfNatNat
(nat_lit 38))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 39)
(@_root_.instOfNatNat
(nat_lit 39))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 40)
(@_root_.instOfNatNat
(nat_lit 40))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn (*anyopaque, usize, mem.Alignment, usize) ?[*]u8")
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn (*anyopaque, []u8, mem.Alignment, usize, usize) bool")
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn (*anyopaque, []u8, mem.Alignment, usize, usize) ?[*]u8")
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn (*anyopaque, []u8, mem.Alignment, usize) void")
(@_root_.List.nil
@_root_.Air2Lean.Ty)))))))))))))))))))))))))))))))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Layout
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_3
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_4
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_2
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_1
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_4
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_12
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_13
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_14
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_15
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_16
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_12
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_17
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_17
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_18
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_28
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_19
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_12
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_20
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_20
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_21
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_15
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_15
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_15
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_15
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.nil
@_root_.Air2Lean.Layout)))))))))))))))))))))))))))))))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Global
(@_root_.List.nil
@_root_.Air2Lean.Global))
(@_root_.List.toArray
@_root_.Air2Lean.Identity.Record
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"atomics.sbRelaxed"
(@_root_.Option.some
@_root_.String
"root")
"atomics.sbRelaxed"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"atomic.Value(u32)"
(@_root_.Option.some
@_root_.String
"std")
"atomic.Value(u32)"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"Thread.SpawnConfig"
(@_root_.Option.some
@_root_.String
"std")
"Thread.SpawnConfig"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"Thread"
(@_root_.Option.some
@_root_.String
"std")
"Thread"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"atomics.SbCtx"
(@_root_.Option.some
@_root_.String
"root")
"atomics.SbCtx"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"mem.Allocator"
(@_root_.Option.some
@_root_.String
"std")
"mem.Allocator"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"Thread.PosixThreadImpl"
(@_root_.Option.some
@_root_.String
"std")
"Thread.PosixThreadImpl"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"mem.Allocator.VTable"
(@_root_.Option.some
@_root_.String
"std")
"mem.Allocator.VTable"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"c.pthread_t__opaque_1"
(@_root_.Option.some
@_root_.String
"std")
"c.pthread_t__opaque_1"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"atomic.Value(u32).init"
(@_root_.Option.some
@_root_.String
"std")
"atomic.Value(u32).init"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"atomic.Value(u32).init"
(@_root_.Option.some
@_root_.String
"std")
"atomic.Value(u32).init"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"Thread.spawn__anon_f596b82cf015"
(@_root_.Option.some
@_root_.String
"std")
"Thread.spawn__anon_f596b82cf015"
(@_root_.Option.some
@_root_.String
"f596b82cf015e1962f4d4f1b3befc15c1020cbc5c214929ca2f14512568988eb"))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"atomics.sb"
(@_root_.Option.some
@_root_.String
"root")
"atomics.sb"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"Thread.spawn__anon_f596b82cf015"
(@_root_.Option.some
@_root_.String
"std")
"Thread.spawn__anon_f596b82cf015"
(@_root_.Option.some
@_root_.String
"f596b82cf015e1962f4d4f1b3befc15c1020cbc5c214929ca2f14512568988eb"))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"atomics.sb"
(@_root_.Option.some
@_root_.String
"root")
"atomics.sb"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"Thread.join"
(@_root_.Option.some
@_root_.String
"std")
"Thread.join"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"Thread.join"
(@_root_.Option.some
@_root_.String
"std")
"Thread.join"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"Thread.join"
(@_root_.Option.some
@_root_.String
"std")
"Thread.join"
(@_root_.Option.none
@_root_.String))
(@_root_.List.nil
@_root_.Air2Lean.Identity.Record))))))))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.ExternDecl
(@_root_.List.nil
@_root_.Air2Lean.ExternDecl))
(@_root_.Option.none
@_root_.Air2Lean.ExportDecl)
(@_root_.List.toArray
@_root_.Nat
(@_root_.List.nil
@_root_.Nat))
(@_root_.List.toArray
@_root_.String
(@_root_.List.cons
@_root_.String
"for_len"
(@_root_.List.cons
@_root_.String
"copy_len"
(@_root_.List.cons
@_root_.String
"slice_end"
(@_root_.List.cons
@_root_.String
"slice_sentinel"
(@_root_.List.cons
@_root_.String
"slice_nonnull"
(@_root_.List.nil
@_root_.String)))))))
(@_root_.List.toArray
@_root_.Air2Lean.ConstProjection
(@_root_.List.nil
@_root_.Air2Lean.ConstProjection))
(@_root_.List.toArray
@_root_.Air2Lean.FnSig
(@_root_.List.nil
@_root_.Air2Lean.FnSig))
@_root_.Air2Lean.IoModel.std
"macos"
(@_root_.Option.some
@_root_.String
"[\"0.16.0\",\"aarch64-macos.13.0...15.6-none\",\"none\",\"apple_m1\",[\"aes\",\"aggressive_fma\",\"alternate_sextload_cvt_f32_pattern\",\"altnzcv\",\"am\",\"arith_bcc_fusion\",\"arith_cbz_fusion\",\"ccdp\",\"ccidx\",\"ccpp\",\"complxnum\",\"contextidr_el2\",\"crc\",\"disable_latency_sched_heuristic\",\"dit\",\"dotprod\",\"el2vmsa\",\"el3\",\"flagm\",\"fp16fml\",\"fp_armv8\",\"fptoint\",\"fullfp16\",\"fuse_address\",\"fuse_aes\",\"fuse_arith_logic\",\"fuse_crypto_eor\",\"fuse_csel\",\"fuse_literals\",\"jsconv\",\"lor\",\"lse\",\"lse2\",\"mpam\",\"neon\",\"nv\",\"pan\",\"pan_rwv\",\"pauth\",\"perfmon\",\"predres\",\"ras\",\"rcpc\",\"rcpc_immo\",\"rdm\",\"sb\",\"sel2\",\"sha2\",\"sha3\",\"specrestrict\",\"ssbs\",\"store_pair_suppress\",\"tlb_rmi\",\"tracev8_4\",\"uaops\",\"v8_1a\",\"v8_2a\",\"v8_3a\",\"v8_4a\",\"v8a\",\"vh\",\"zcm_fpr64\",\"zcm_gpr64\",\"zcz\",\"zcz_gp\"],\"ReleaseSafe\",\"stage2_llvm\",true,\"static\"]")
(@_root_.Option.none
(@_root_.Array
@_root_.String))
(@_root_.List.toArray
@_root_.String
(@_root_.List.nil
@_root_.String))
(@_root_.List.toArray
@_root_.Air2Lean.AbiCall
(@_root_.List.nil
@_root_.Air2Lean.AbiCall))
shared_6
(@_root_.Air2Lean.NameBlocks.mk
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))))

noncomputable def source_8 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
shared_0
"atomics.stackPush"
(@_root_.List.toArray
@_root_.Nat
(@_root_.List.nil
@_root_.Nat))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 77)
(@_root_.instOfNatNat
(nat_lit 77)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
@_root_.Air2Lean.Op.alloc)
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 78)
(@_root_.instOfNatNat
(nat_lit 78)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"atomic.Value(u32).init"
@_root_.Bool.false
(@_root_.Option.none
@_root_.String))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 0)
(@_root_.instOfNat
(nat_lit 0))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.elemPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 0)
(@_root_.instOfNat
(nat_lit 0))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5))))
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 0)
(@_root_.instOfNat
(nat_lit 0))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.elemPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 1)
(@_root_.instOfNat
(nat_lit 1))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7))))
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 0)
(@_root_.instOfNat
(nat_lit 0))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.elemPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 2)
(@_root_.instOfNat
(nat_lit 2))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9))))
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 0)
(@_root_.instOfNat
(nat_lit 0))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 79)
(@_root_.instOfNatNat
(nat_lit 79)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"s")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 80)
(@_root_.instOfNatNat
(nat_lit 80)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
@_root_.Air2Lean.Op.alloc)
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12))))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14))))
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 1)
(@_root_.instOfNat
(nat_lit 1))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 81)
(@_root_.instOfNatNat
(nat_lit 81)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"c1")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 82)
(@_root_.instOfNatNat
(nat_lit 82)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
@_root_.Air2Lean.Op.alloc)
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17))))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 20)
(@_root_.instOfNatNat
(nat_lit 20)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19))))
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 2)
(@_root_.instOfNat
(nat_lit 2))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 83)
(@_root_.instOfNatNat
(nat_lit 83)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"c2")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 84)
(@_root_.instOfNatNat
(nat_lit 84)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 21)
(@_root_.instOfNatNat
(nat_lit 21)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12)))
(@_root_.Air2Lean.Op.aggregateInit
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 85)
(@_root_.instOfNatNat
(nat_lit 85)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 22)
(@_root_.instOfNatNat
(nat_lit 22)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"Thread.spawn__anon_26267c27c875"
@_root_.Bool.false
(@_root_.Option.some
@_root_.String
"atomics.push"))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.agg
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15)))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 16777216)
(@_root_.instOfNat
(nat_lit 16777216))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.optNull
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 21)
(@_root_.instOfNatNat
(nat_lit 21))))
(@_root_.List.nil
@_root_.Air2Lean.Val))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 23)
(@_root_.instOfNatNat
(nat_lit 23)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17)))
(@_root_.Air2Lean.Op.try
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 22)
(@_root_.instOfNatNat
(nat_lit 22))))
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 24)
(@_root_.instOfNatNat
(nat_lit 24)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18)))
(@_root_.Air2Lean.Op.errCode
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 22)
(@_root_.instOfNatNat
(nat_lit 22))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 86)
(@_root_.instOfNatNat
(nat_lit 86)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 25)
(@_root_.instOfNatNat
(nat_lit 25)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19)))
(@_root_.Air2Lean.Op.bitcast
@_root_.Bool.false
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 24)
(@_root_.instOfNatNat
(nat_lit 24))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 26)
(@_root_.instOfNatNat
(nat_lit 26)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.wrapErr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 25)
(@_root_.instOfNatNat
(nat_lit 25))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 27)
(@_root_.instOfNatNat
(nat_lit 27)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 20)
(@_root_.instOfNatNat
(nat_lit 20)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 26)
(@_root_.instOfNatNat
(nat_lit 26))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 87)
(@_root_.instOfNatNat
(nat_lit 87)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"h1")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 23)
(@_root_.instOfNatNat
(nat_lit 23)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 88)
(@_root_.instOfNatNat
(nat_lit 88)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 28)
(@_root_.instOfNatNat
(nat_lit 28)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12)))
(@_root_.Air2Lean.Op.aggregateInit
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 89)
(@_root_.instOfNatNat
(nat_lit 89)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 29)
(@_root_.instOfNatNat
(nat_lit 29)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"Thread.spawn__anon_26267c27c875"
@_root_.Bool.false
(@_root_.Option.some
@_root_.String
"atomics.push"))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.agg
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15)))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 16777216)
(@_root_.instOfNat
(nat_lit 16777216))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.optNull
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 28)
(@_root_.instOfNatNat
(nat_lit 28))))
(@_root_.List.nil
@_root_.Air2Lean.Val))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 30)
(@_root_.instOfNatNat
(nat_lit 30)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17)))
(@_root_.Air2Lean.Op.try
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 29)
(@_root_.instOfNatNat
(nat_lit 29))))
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 31)
(@_root_.instOfNatNat
(nat_lit 31)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18)))
(@_root_.Air2Lean.Op.errCode
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 29)
(@_root_.instOfNatNat
(nat_lit 29))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 90)
(@_root_.instOfNatNat
(nat_lit 90)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 91)
(@_root_.instOfNatNat
(nat_lit 91)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 32)
(@_root_.instOfNatNat
(nat_lit 32)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"Thread.join"
@_root_.Bool.false
(@_root_.Option.none
@_root_.String))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 23)
(@_root_.instOfNatNat
(nat_lit 23))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 92)
(@_root_.instOfNatNat
(nat_lit 92)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 33)
(@_root_.instOfNatNat
(nat_lit 33)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19)))
(@_root_.Air2Lean.Op.bitcast
@_root_.Bool.false
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 31)
(@_root_.instOfNatNat
(nat_lit 31))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 34)
(@_root_.instOfNatNat
(nat_lit 34)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.wrapErr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 33)
(@_root_.instOfNatNat
(nat_lit 33))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 35)
(@_root_.instOfNatNat
(nat_lit 35)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 20)
(@_root_.instOfNatNat
(nat_lit 20)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 34)
(@_root_.instOfNatNat
(nat_lit 34))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 93)
(@_root_.instOfNatNat
(nat_lit 93)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"h2")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 30)
(@_root_.instOfNatNat
(nat_lit 30)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 94)
(@_root_.instOfNatNat
(nat_lit 94)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 95)
(@_root_.instOfNatNat
(nat_lit 95)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 36)
(@_root_.instOfNatNat
(nat_lit 36)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"Thread.join"
@_root_.Bool.false
(@_root_.Option.none
@_root_.String))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 23)
(@_root_.instOfNatNat
(nat_lit 23))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 96)
(@_root_.instOfNatNat
(nat_lit 96)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 97)
(@_root_.instOfNatNat
(nat_lit 97)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 37)
(@_root_.instOfNatNat
(nat_lit 37)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"Thread.join"
@_root_.Bool.false
(@_root_.Option.none
@_root_.String))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 30)
(@_root_.instOfNatNat
(nat_lit 30))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 98)
(@_root_.instOfNatNat
(nat_lit 98)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 38)
(@_root_.instOfNatNat
(nat_lit 38)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 99)
(@_root_.instOfNatNat
(nat_lit 99)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 39)
(@_root_.instOfNatNat
(nat_lit 39)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 24)
(@_root_.instOfNatNat
(nat_lit 24)))
(@_root_.Air2Lean.Op.bitcast
@_root_.Bool.false
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 38)
(@_root_.instOfNatNat
(nat_lit 38))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 100)
(@_root_.instOfNatNat
(nat_lit 100)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 40)
(@_root_.instOfNatNat
(nat_lit 40)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.Air2Lean.Op.block
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 101)
(@_root_.instOfNatNat
(nat_lit 101)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"self")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 39)
(@_root_.instOfNatNat
(nat_lit 39)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 102)
(@_root_.instOfNatNat
(nat_lit 102)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"order")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.enumTag
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 25)
(@_root_.instOfNatNat
(nat_lit 25)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 2)
(@_root_.instOfNat
(nat_lit 2)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 103)
(@_root_.instOfNatNat
(nat_lit 103)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 41)
(@_root_.instOfNatNat
(nat_lit 41)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 28)
(@_root_.instOfNatNat
(nat_lit 28)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 39)
(@_root_.instOfNatNat
(nat_lit 39))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 42)
(@_root_.instOfNatNat
(nat_lit 42)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.Air2Lean.Op.atomicLoad
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 41)
(@_root_.instOfNatNat
(nat_lit 41))))
@_root_.Air2Lean.AtomicOrder.acquire))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 104)
(@_root_.instOfNatNat
(nat_lit 104)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 43)
(@_root_.instOfNatNat
(nat_lit 43)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 20)
(@_root_.instOfNatNat
(nat_lit 20)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 40)
(@_root_.instOfNatNat
(nat_lit 40)))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 42)
(@_root_.instOfNatNat
(nat_lit 42))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 105)
(@_root_.instOfNatNat
(nat_lit 105)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"top")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 40)
(@_root_.instOfNatNat
(nat_lit 40)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 106)
(@_root_.instOfNatNat
(nat_lit 106)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 44)
(@_root_.instOfNatNat
(nat_lit 44)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.Air2Lean.Op.arith
@_root_.Air2Lean.ArithOp.mul
@_root_.Air2Lean.Mode.checked
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 100)
(@_root_.instOfNat
(nat_lit 100))))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 40)
(@_root_.instOfNatNat
(nat_lit 40))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 107)
(@_root_.instOfNatNat
(nat_lit 107)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 45)
(@_root_.instOfNatNat
(nat_lit 45)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 108)
(@_root_.instOfNatNat
(nat_lit 108)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 46)
(@_root_.instOfNatNat
(nat_lit 46)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.Air2Lean.Op.intCast
@_root_.Bool.false
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 40)
(@_root_.instOfNatNat
(nat_lit 40))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 47)
(@_root_.instOfNatNat
(nat_lit 47)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 29)
(@_root_.instOfNatNat
(nat_lit 29)))
(@_root_.Air2Lean.Op.cmp
@_root_.Air2Lean.CmpOp.lt
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 46)
(@_root_.instOfNatNat
(nat_lit 46))))
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 3)
(@_root_.instOfNat
(nat_lit 3))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 48)
(@_root_.instOfNatNat
(nat_lit 48)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.block
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 49)
(@_root_.instOfNatNat
(nat_lit 49)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 20)
(@_root_.instOfNatNat
(nat_lit 20)))
(@_root_.Air2Lean.Op.condBr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 47)
(@_root_.instOfNatNat
(nat_lit 47))))
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 50)
(@_root_.instOfNatNat
(nat_lit 50)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 20)
(@_root_.instOfNatNat
(nat_lit 20)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 48)
(@_root_.instOfNatNat
(nat_lit 48)))
@_root_.Air2Lean.Val.void))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 51)
(@_root_.instOfNatNat
(nat_lit 51)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 20)
(@_root_.instOfNatNat
(nat_lit 20)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"debug.FullPanic((function 'defaultPanic')).outOfBounds"
@_root_.Bool.true
(@_root_.Option.none
@_root_.String))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 46)
(@_root_.instOfNatNat
(nat_lit 46))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 3)
(@_root_.instOfNat
(nat_lit 3))))
(@_root_.List.nil
@_root_.Air2Lean.Val))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 52)
(@_root_.instOfNatNat
(nat_lit 52)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 20)
(@_root_.instOfNatNat
(nat_lit 20)))
@_root_.Air2Lean.Op.unreach)
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 53)
(@_root_.instOfNatNat
(nat_lit 53)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.Air2Lean.Op.ptrElemVal
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 45)
(@_root_.instOfNatNat
(nat_lit 45))))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 46)
(@_root_.instOfNatNat
(nat_lit 46))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 109)
(@_root_.instOfNatNat
(nat_lit 109)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 54)
(@_root_.instOfNatNat
(nat_lit 54)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.Air2Lean.Op.arith
@_root_.Air2Lean.ArithOp.mul
@_root_.Air2Lean.Mode.checked
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 10)
(@_root_.instOfNat
(nat_lit 10))))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 53)
(@_root_.instOfNatNat
(nat_lit 53))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 110)
(@_root_.instOfNatNat
(nat_lit 110)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 55)
(@_root_.instOfNatNat
(nat_lit 55)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.Air2Lean.Op.arith
@_root_.Air2Lean.ArithOp.add
@_root_.Air2Lean.Mode.checked
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 44)
(@_root_.instOfNatNat
(nat_lit 44))))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 54)
(@_root_.instOfNatNat
(nat_lit 54))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 111)
(@_root_.instOfNatNat
(nat_lit 111)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 56)
(@_root_.instOfNatNat
(nat_lit 56)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 112)
(@_root_.instOfNatNat
(nat_lit 112)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 57)
(@_root_.instOfNatNat
(nat_lit 57)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 113)
(@_root_.instOfNatNat
(nat_lit 113)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 58)
(@_root_.instOfNatNat
(nat_lit 58)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.Air2Lean.Op.intCast
@_root_.Bool.false
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 40)
(@_root_.instOfNatNat
(nat_lit 40))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 59)
(@_root_.instOfNatNat
(nat_lit 59)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 29)
(@_root_.instOfNatNat
(nat_lit 29)))
(@_root_.Air2Lean.Op.cmp
@_root_.Air2Lean.CmpOp.lt
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 58)
(@_root_.instOfNatNat
(nat_lit 58))))
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 3)
(@_root_.instOfNat
(nat_lit 3))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 60)
(@_root_.instOfNatNat
(nat_lit 60)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.block
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 61)
(@_root_.instOfNatNat
(nat_lit 61)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 20)
(@_root_.instOfNatNat
(nat_lit 20)))
(@_root_.Air2Lean.Op.condBr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 59)
(@_root_.instOfNatNat
(nat_lit 59))))
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 62)
(@_root_.instOfNatNat
(nat_lit 62)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 20)
(@_root_.instOfNatNat
(nat_lit 20)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 60)
(@_root_.instOfNatNat
(nat_lit 60)))
@_root_.Air2Lean.Val.void))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 63)
(@_root_.instOfNatNat
(nat_lit 63)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 20)
(@_root_.instOfNatNat
(nat_lit 20)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"debug.FullPanic((function 'defaultPanic')).outOfBounds"
@_root_.Bool.true
(@_root_.Option.none
@_root_.String))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 58)
(@_root_.instOfNatNat
(nat_lit 58))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 3)
(@_root_.instOfNat
(nat_lit 3))))
(@_root_.List.nil
@_root_.Air2Lean.Val))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 64)
(@_root_.instOfNatNat
(nat_lit 64)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 20)
(@_root_.instOfNatNat
(nat_lit 20)))
@_root_.Air2Lean.Op.unreach)
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 65)
(@_root_.instOfNatNat
(nat_lit 65)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.Air2Lean.Op.ptrElemVal
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 57)
(@_root_.instOfNatNat
(nat_lit 57))))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 58)
(@_root_.instOfNatNat
(nat_lit 58))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 114)
(@_root_.instOfNatNat
(nat_lit 114)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 66)
(@_root_.instOfNatNat
(nat_lit 66)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.Air2Lean.Op.intCast
@_root_.Bool.false
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 65)
(@_root_.instOfNatNat
(nat_lit 65))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 67)
(@_root_.instOfNatNat
(nat_lit 67)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 29)
(@_root_.instOfNatNat
(nat_lit 29)))
(@_root_.Air2Lean.Op.cmp
@_root_.Air2Lean.CmpOp.lt
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 66)
(@_root_.instOfNatNat
(nat_lit 66))))
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 3)
(@_root_.instOfNat
(nat_lit 3))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 68)
(@_root_.instOfNatNat
(nat_lit 68)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.block
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 69)
(@_root_.instOfNatNat
(nat_lit 69)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 20)
(@_root_.instOfNatNat
(nat_lit 20)))
(@_root_.Air2Lean.Op.condBr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 67)
(@_root_.instOfNatNat
(nat_lit 67))))
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 70)
(@_root_.instOfNatNat
(nat_lit 70)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 20)
(@_root_.instOfNatNat
(nat_lit 20)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 68)
(@_root_.instOfNatNat
(nat_lit 68)))
@_root_.Air2Lean.Val.void))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 71)
(@_root_.instOfNatNat
(nat_lit 71)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 20)
(@_root_.instOfNatNat
(nat_lit 20)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"debug.FullPanic((function 'defaultPanic')).outOfBounds"
@_root_.Bool.true
(@_root_.Option.none
@_root_.String))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 66)
(@_root_.instOfNatNat
(nat_lit 66))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 3)
(@_root_.instOfNat
(nat_lit 3))))
(@_root_.List.nil
@_root_.Air2Lean.Val))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 72)
(@_root_.instOfNatNat
(nat_lit 72)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 20)
(@_root_.instOfNatNat
(nat_lit 20)))
@_root_.Air2Lean.Op.unreach)
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 73)
(@_root_.instOfNatNat
(nat_lit 73)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.Air2Lean.Op.ptrElemVal
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 56)
(@_root_.instOfNatNat
(nat_lit 56))))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 66)
(@_root_.instOfNatNat
(nat_lit 66))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 115)
(@_root_.instOfNatNat
(nat_lit 115)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 74)
(@_root_.instOfNatNat
(nat_lit 74)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.Air2Lean.Op.arith
@_root_.Air2Lean.ArithOp.add
@_root_.Air2Lean.Mode.checked
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 55)
(@_root_.instOfNatNat
(nat_lit 55))))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 73)
(@_root_.instOfNatNat
(nat_lit 73))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 116)
(@_root_.instOfNatNat
(nat_lit 116)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 75)
(@_root_.instOfNatNat
(nat_lit 75)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.wrapErrPayload
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 74)
(@_root_.instOfNatNat
(nat_lit 74))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 76)
(@_root_.instOfNatNat
(nat_lit 76)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 20)
(@_root_.instOfNatNat
(nat_lit 20)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 75)
(@_root_.instOfNatNat
(nat_lit 75))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Ty
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.errorUnion
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.void
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 31)
(@_root_.instOfNatNat
(nat_lit 31))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
shared_23
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn (u32) atomic.Value(u32)")
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.int
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 32)
(@_root_.instOfNatNat
(nat_lit 32))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 32)
(@_root_.instOfNatNat
(nat_lit 32))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.int
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 64)
(@_root_.instOfNatNat
(nat_lit 64))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 33)
(@_root_.instOfNatNat
(nat_lit 33))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.tuple
(@_root_.List.toArray
@_root_.Nat
(@_root_.List.cons
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.List.nil
@_root_.Nat))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.errorUnion
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn (Thread.SpawnConfig, struct { *atomics.PushCtx }) error{LockedMemoryLimitExceeded,OutOfMemory,SystemResources,ThreadQuotaExceeded,Unexpected}!Thread")
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.struct
"Thread.SpawnConfig"
"auto"
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"stack_size"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9))))
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"allocator"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat))))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.optional
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 34)
(@_root_.instOfNatNat
(nat_lit 34))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.thread
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.errorSet
(@_root_.Option.some
(@_root_.Array
@_root_.String)
(@_root_.List.toArray
@_root_.String
(@_root_.List.cons
@_root_.String
"LockedMemoryLimitExceeded"
(@_root_.List.cons
@_root_.String
"OutOfMemory"
(@_root_.List.cons
@_root_.String
"SystemResources"
(@_root_.List.cons
@_root_.String
"ThreadQuotaExceeded"
(@_root_.List.cons
@_root_.String
"Unexpected"
(@_root_.List.nil
@_root_.String)))))))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.errorSet
(@_root_.Option.some
(@_root_.Array
@_root_.String)
(@_root_.List.toArray
@_root_.String
(@_root_.List.cons
@_root_.String
"LockedMemoryLimitExceeded"
(@_root_.List.cons
@_root_.String
"OutOfMemory"
(@_root_.List.cons
@_root_.String
"SystemResources"
(@_root_.List.cons
@_root_.String
"ThreadQuotaExceeded"
(@_root_.List.cons
@_root_.String
"Unexpected"
(@_root_.List.nil
@_root_.String)))))))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.noreturn
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn (Thread) void")
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.enum
"builtin.AtomicOrder"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 36)
(@_root_.instOfNatNat
(nat_lit 36)))
@_root_.Bool.true
shared_8)
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 24)
(@_root_.instOfNatNat
(nat_lit 24))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 24)
(@_root_.instOfNatNat
(nat_lit 24))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.bool
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn (usize, usize) noreturn")
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.struct
"atomics.Stack"
"auto"
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"head"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"next"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 32)
(@_root_.instOfNatNat
(nat_lit 32))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat))))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.array
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
@_root_.Bool.false)
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.struct
"atomics.PushCtx"
"auto"
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"s"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"node"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat))))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.struct
"mem.Allocator"
"auto"
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"ptr"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 37)
(@_root_.instOfNatNat
(nat_lit 37))))
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"vtable"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 38)
(@_root_.instOfNatNat
(nat_lit 38))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat))))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.struct
"Thread.PosixThreadImpl"
"auto"
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"handle"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 39)
(@_root_.instOfNatNat
(nat_lit 39))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.int
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 40)
(@_root_.instOfNatNat
(nat_lit 40))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 41)
(@_root_.instOfNatNat
(nat_lit 41))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 42)
(@_root_.instOfNatNat
(nat_lit 42))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.opaque
"anyopaque")
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.struct
"mem.Allocator.VTable"
"auto"
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"alloc"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 43)
(@_root_.instOfNatNat
(nat_lit 43))))
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"resize"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 44)
(@_root_.instOfNatNat
(nat_lit 44))))
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"remap"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 45)
(@_root_.instOfNatNat
(nat_lit 45))))
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"free"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 46)
(@_root_.instOfNatNat
(nat_lit 46))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat))))))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.opaque
"c.pthread_t__opaque_1")
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 47)
(@_root_.instOfNatNat
(nat_lit 47))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 48)
(@_root_.instOfNatNat
(nat_lit 48))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 49)
(@_root_.instOfNatNat
(nat_lit 49))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 50)
(@_root_.instOfNatNat
(nat_lit 50))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn (*anyopaque, usize, mem.Alignment, usize) ?[*]u8")
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn (*anyopaque, []u8, mem.Alignment, usize, usize) bool")
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn (*anyopaque, []u8, mem.Alignment, usize, usize) ?[*]u8")
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn (*anyopaque, []u8, mem.Alignment, usize) void")
(@_root_.List.nil
@_root_.Air2Lean.Ty)))))))))))))))))))))))))))))))))))))))))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Layout
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_3
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_4
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_4
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_2
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_1
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_4
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_4
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_15
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_12
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_13
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_14
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_16
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_12
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_17
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_17
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_4
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_18
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_4
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_18
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_26
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_27
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_19
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_19
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_12
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_18
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_20
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_20
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_21
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_15
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_15
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_15
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_15
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.nil
@_root_.Air2Lean.Layout)))))))))))))))))))))))))))))))))))))))))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Global
(@_root_.List.nil
@_root_.Air2Lean.Global))
(@_root_.List.toArray
@_root_.Air2Lean.Identity.Record
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"atomics.stackPush"
(@_root_.Option.some
@_root_.String
"root")
"atomics.stackPush"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"atomic.Value(u32)"
(@_root_.Option.some
@_root_.String
"std")
"atomic.Value(u32)"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"Thread.SpawnConfig"
(@_root_.Option.some
@_root_.String
"std")
"Thread.SpawnConfig"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"Thread"
(@_root_.Option.some
@_root_.String
"std")
"Thread"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"builtin.AtomicOrder"
(@_root_.Option.some
@_root_.String
"std")
"builtin.AtomicOrder"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"atomics.Stack"
(@_root_.Option.some
@_root_.String
"root")
"atomics.Stack"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"atomics.PushCtx"
(@_root_.Option.some
@_root_.String
"root")
"atomics.PushCtx"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"mem.Allocator"
(@_root_.Option.some
@_root_.String
"std")
"mem.Allocator"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"Thread.PosixThreadImpl"
(@_root_.Option.some
@_root_.String
"std")
"Thread.PosixThreadImpl"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"mem.Allocator.VTable"
(@_root_.Option.some
@_root_.String
"std")
"mem.Allocator.VTable"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"c.pthread_t__opaque_1"
(@_root_.Option.some
@_root_.String
"std")
"c.pthread_t__opaque_1"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"atomic.Value(u32).init"
(@_root_.Option.some
@_root_.String
"std")
"atomic.Value(u32).init"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"Thread.spawn__anon_26267c27c875"
(@_root_.Option.some
@_root_.String
"std")
"Thread.spawn__anon_26267c27c875"
(@_root_.Option.some
@_root_.String
"26267c27c8758ddd3fc55b8bb171c88e03d4452dbffca615a96b86ec4ba28423"))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"atomics.push"
(@_root_.Option.some
@_root_.String
"root")
"atomics.push"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"Thread.spawn__anon_26267c27c875"
(@_root_.Option.some
@_root_.String
"std")
"Thread.spawn__anon_26267c27c875"
(@_root_.Option.some
@_root_.String
"26267c27c8758ddd3fc55b8bb171c88e03d4452dbffca615a96b86ec4ba28423"))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"atomics.push"
(@_root_.Option.some
@_root_.String
"root")
"atomics.push"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"Thread.join"
(@_root_.Option.some
@_root_.String
"std")
"Thread.join"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"Thread.join"
(@_root_.Option.some
@_root_.String
"std")
"Thread.join"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"Thread.join"
(@_root_.Option.some
@_root_.String
"std")
"Thread.join"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"debug.FullPanic((function 'defaultPanic')).outOfBounds"
(@_root_.Option.some
@_root_.String
"std")
"debug.FullPanic((function 'defaultPanic')).outOfBounds"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"debug.FullPanic((function 'defaultPanic')).outOfBounds"
(@_root_.Option.some
@_root_.String
"std")
"debug.FullPanic((function 'defaultPanic')).outOfBounds"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"debug.FullPanic((function 'defaultPanic')).outOfBounds"
(@_root_.Option.some
@_root_.String
"std")
"debug.FullPanic((function 'defaultPanic')).outOfBounds"
(@_root_.Option.none
@_root_.String))
(@_root_.List.nil
@_root_.Air2Lean.Identity.Record))))))))))))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.ExternDecl
(@_root_.List.nil
@_root_.Air2Lean.ExternDecl))
(@_root_.Option.none
@_root_.Air2Lean.ExportDecl)
(@_root_.List.toArray
@_root_.Nat
(@_root_.List.nil
@_root_.Nat))
(@_root_.List.toArray
@_root_.String
(@_root_.List.cons
@_root_.String
"for_len"
(@_root_.List.cons
@_root_.String
"copy_len"
(@_root_.List.cons
@_root_.String
"slice_end"
(@_root_.List.cons
@_root_.String
"slice_sentinel"
(@_root_.List.cons
@_root_.String
"slice_nonnull"
(@_root_.List.nil
@_root_.String)))))))
(@_root_.List.toArray
@_root_.Air2Lean.ConstProjection
(@_root_.List.nil
@_root_.Air2Lean.ConstProjection))
(@_root_.List.toArray
@_root_.Air2Lean.FnSig
(@_root_.List.nil
@_root_.Air2Lean.FnSig))
@_root_.Air2Lean.IoModel.std
"macos"
(@_root_.Option.some
@_root_.String
"[\"0.16.0\",\"aarch64-macos.13.0...15.6-none\",\"none\",\"apple_m1\",[\"aes\",\"aggressive_fma\",\"alternate_sextload_cvt_f32_pattern\",\"altnzcv\",\"am\",\"arith_bcc_fusion\",\"arith_cbz_fusion\",\"ccdp\",\"ccidx\",\"ccpp\",\"complxnum\",\"contextidr_el2\",\"crc\",\"disable_latency_sched_heuristic\",\"dit\",\"dotprod\",\"el2vmsa\",\"el3\",\"flagm\",\"fp16fml\",\"fp_armv8\",\"fptoint\",\"fullfp16\",\"fuse_address\",\"fuse_aes\",\"fuse_arith_logic\",\"fuse_crypto_eor\",\"fuse_csel\",\"fuse_literals\",\"jsconv\",\"lor\",\"lse\",\"lse2\",\"mpam\",\"neon\",\"nv\",\"pan\",\"pan_rwv\",\"pauth\",\"perfmon\",\"predres\",\"ras\",\"rcpc\",\"rcpc_immo\",\"rdm\",\"sb\",\"sel2\",\"sha2\",\"sha3\",\"specrestrict\",\"ssbs\",\"store_pair_suppress\",\"tlb_rmi\",\"tracev8_4\",\"uaops\",\"v8_1a\",\"v8_2a\",\"v8_3a\",\"v8_4a\",\"v8a\",\"vh\",\"zcm_fpr64\",\"zcm_gpr64\",\"zcz\",\"zcz_gp\"],\"ReleaseSafe\",\"stage2_llvm\",true,\"static\"]")
(@_root_.Option.none
(@_root_.Array
@_root_.String))
(@_root_.List.toArray
@_root_.String
(@_root_.List.nil
@_root_.String))
(@_root_.List.toArray
@_root_.Air2Lean.AbiCall
(@_root_.List.nil
@_root_.Air2Lean.AbiCall))
shared_6
(@_root_.Air2Lean.NameBlocks.mk
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))))

noncomputable def source_9 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
shared_0
"atomics.twoPlusTwoW"
(@_root_.List.toArray
@_root_.Nat
(@_root_.List.nil
@_root_.Nat))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 47)
(@_root_.instOfNatNat
(nat_lit 47)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
@_root_.Air2Lean.Op.alloc)
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 48)
(@_root_.instOfNatNat
(nat_lit 48)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"atomic.Value(u32).init"
@_root_.Bool.false
(@_root_.Option.none
@_root_.String))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 0)
(@_root_.instOfNat
(nat_lit 0))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 49)
(@_root_.instOfNatNat
(nat_lit 49)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"x")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 50)
(@_root_.instOfNatNat
(nat_lit 50)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
@_root_.Air2Lean.Op.alloc)
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 51)
(@_root_.instOfNatNat
(nat_lit 51)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"atomic.Value(u32).init"
@_root_.Bool.false
(@_root_.Option.none
@_root_.String))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 0)
(@_root_.instOfNat
(nat_lit 0))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3))))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 52)
(@_root_.instOfNatNat
(nat_lit 52)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"y")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 53)
(@_root_.instOfNatNat
(nat_lit 53)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
@_root_.Air2Lean.Op.alloc)
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7))))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9))))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 54)
(@_root_.instOfNatNat
(nat_lit 54)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"c1")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 55)
(@_root_.instOfNatNat
(nat_lit 55)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
@_root_.Air2Lean.Op.alloc)
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12))))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14))))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 56)
(@_root_.instOfNatNat
(nat_lit 56)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"c2")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 57)
(@_root_.instOfNatNat
(nat_lit 57)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.aggregateInit
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 58)
(@_root_.instOfNatNat
(nat_lit 58)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"Thread.spawn__anon_99d3205b4060"
@_root_.Bool.false
(@_root_.Option.some
@_root_.String
"atomics.ww"))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.agg
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 16777216)
(@_root_.instOfNat
(nat_lit 16777216))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.optNull
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
(@_root_.List.nil
@_root_.Air2Lean.Val))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14)))
(@_root_.Air2Lean.Op.try
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17))))
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15)))
(@_root_.Air2Lean.Op.errCode
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 59)
(@_root_.instOfNatNat
(nat_lit 59)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 20)
(@_root_.instOfNatNat
(nat_lit 20)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16)))
(@_root_.Air2Lean.Op.bitcast
@_root_.Bool.false
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 21)
(@_root_.instOfNatNat
(nat_lit 21)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.wrapErr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 20)
(@_root_.instOfNatNat
(nat_lit 20))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 22)
(@_root_.instOfNatNat
(nat_lit 22)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 21)
(@_root_.instOfNatNat
(nat_lit 21))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 60)
(@_root_.instOfNatNat
(nat_lit 60)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"h1")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 61)
(@_root_.instOfNatNat
(nat_lit 61)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 23)
(@_root_.instOfNatNat
(nat_lit 23)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.aggregateInit
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 62)
(@_root_.instOfNatNat
(nat_lit 62)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 24)
(@_root_.instOfNatNat
(nat_lit 24)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"Thread.spawn__anon_99d3205b4060"
@_root_.Bool.false
(@_root_.Option.some
@_root_.String
"atomics.ww"))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.agg
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 16777216)
(@_root_.instOfNat
(nat_lit 16777216))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.optNull
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 23)
(@_root_.instOfNatNat
(nat_lit 23))))
(@_root_.List.nil
@_root_.Air2Lean.Val))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 25)
(@_root_.instOfNatNat
(nat_lit 25)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14)))
(@_root_.Air2Lean.Op.try
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 24)
(@_root_.instOfNatNat
(nat_lit 24))))
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 26)
(@_root_.instOfNatNat
(nat_lit 26)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15)))
(@_root_.Air2Lean.Op.errCode
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 24)
(@_root_.instOfNatNat
(nat_lit 24))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 63)
(@_root_.instOfNatNat
(nat_lit 63)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 64)
(@_root_.instOfNatNat
(nat_lit 64)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 27)
(@_root_.instOfNatNat
(nat_lit 27)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"Thread.join"
@_root_.Bool.false
(@_root_.Option.none
@_root_.String))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 65)
(@_root_.instOfNatNat
(nat_lit 65)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 28)
(@_root_.instOfNatNat
(nat_lit 28)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16)))
(@_root_.Air2Lean.Op.bitcast
@_root_.Bool.false
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 26)
(@_root_.instOfNatNat
(nat_lit 26))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 29)
(@_root_.instOfNatNat
(nat_lit 29)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.wrapErr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 28)
(@_root_.instOfNatNat
(nat_lit 28))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 30)
(@_root_.instOfNatNat
(nat_lit 30)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 29)
(@_root_.instOfNatNat
(nat_lit 29))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 66)
(@_root_.instOfNatNat
(nat_lit 66)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"h2")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 25)
(@_root_.instOfNatNat
(nat_lit 25)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 67)
(@_root_.instOfNatNat
(nat_lit 67)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 68)
(@_root_.instOfNatNat
(nat_lit 68)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 31)
(@_root_.instOfNatNat
(nat_lit 31)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"Thread.join"
@_root_.Bool.false
(@_root_.Option.none
@_root_.String))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 69)
(@_root_.instOfNatNat
(nat_lit 69)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 70)
(@_root_.instOfNatNat
(nat_lit 70)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 32)
(@_root_.instOfNatNat
(nat_lit 32)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"Thread.join"
@_root_.Bool.false
(@_root_.Option.none
@_root_.String))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 25)
(@_root_.instOfNatNat
(nat_lit 25))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 71)
(@_root_.instOfNatNat
(nat_lit 71)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 33)
(@_root_.instOfNatNat
(nat_lit 33)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 21)
(@_root_.instOfNatNat
(nat_lit 21)))
(@_root_.Air2Lean.Op.bitcast
@_root_.Bool.false
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 72)
(@_root_.instOfNatNat
(nat_lit 72)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 34)
(@_root_.instOfNatNat
(nat_lit 34)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.block
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 73)
(@_root_.instOfNatNat
(nat_lit 73)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"self")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 33)
(@_root_.instOfNatNat
(nat_lit 33)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 74)
(@_root_.instOfNatNat
(nat_lit 74)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"order")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.enumTag
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 22)
(@_root_.instOfNatNat
(nat_lit 22)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 5)
(@_root_.instOfNat
(nat_lit 5)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 75)
(@_root_.instOfNatNat
(nat_lit 75)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 35)
(@_root_.instOfNatNat
(nat_lit 35)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 25)
(@_root_.instOfNatNat
(nat_lit 25)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 33)
(@_root_.instOfNatNat
(nat_lit 33))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 36)
(@_root_.instOfNatNat
(nat_lit 36)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.atomicLoad
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 35)
(@_root_.instOfNatNat
(nat_lit 35))))
@_root_.Air2Lean.AtomicOrder.seqCst))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 76)
(@_root_.instOfNatNat
(nat_lit 76)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 37)
(@_root_.instOfNatNat
(nat_lit 37)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 34)
(@_root_.instOfNatNat
(nat_lit 34)))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 36)
(@_root_.instOfNatNat
(nat_lit 36))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 77)
(@_root_.instOfNatNat
(nat_lit 77)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 38)
(@_root_.instOfNatNat
(nat_lit 38)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.arith
@_root_.Air2Lean.ArithOp.mul
@_root_.Air2Lean.Mode.checked
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 10)
(@_root_.instOfNat
(nat_lit 10))))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 34)
(@_root_.instOfNatNat
(nat_lit 34))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 78)
(@_root_.instOfNatNat
(nat_lit 78)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 39)
(@_root_.instOfNatNat
(nat_lit 39)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 21)
(@_root_.instOfNatNat
(nat_lit 21)))
(@_root_.Air2Lean.Op.bitcast
@_root_.Bool.false
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 79)
(@_root_.instOfNatNat
(nat_lit 79)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 40)
(@_root_.instOfNatNat
(nat_lit 40)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.block
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 80)
(@_root_.instOfNatNat
(nat_lit 80)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"self")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 39)
(@_root_.instOfNatNat
(nat_lit 39)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 81)
(@_root_.instOfNatNat
(nat_lit 81)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"order")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.enumTag
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 22)
(@_root_.instOfNatNat
(nat_lit 22)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 5)
(@_root_.instOfNat
(nat_lit 5)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 82)
(@_root_.instOfNatNat
(nat_lit 82)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 41)
(@_root_.instOfNatNat
(nat_lit 41)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 25)
(@_root_.instOfNatNat
(nat_lit 25)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 39)
(@_root_.instOfNatNat
(nat_lit 39))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 42)
(@_root_.instOfNatNat
(nat_lit 42)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.atomicLoad
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 41)
(@_root_.instOfNatNat
(nat_lit 41))))
@_root_.Air2Lean.AtomicOrder.seqCst))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 83)
(@_root_.instOfNatNat
(nat_lit 83)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 43)
(@_root_.instOfNatNat
(nat_lit 43)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 40)
(@_root_.instOfNatNat
(nat_lit 40)))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 42)
(@_root_.instOfNatNat
(nat_lit 42))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 84)
(@_root_.instOfNatNat
(nat_lit 84)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 44)
(@_root_.instOfNatNat
(nat_lit 44)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.arith
@_root_.Air2Lean.ArithOp.add
@_root_.Air2Lean.Mode.checked
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 38)
(@_root_.instOfNatNat
(nat_lit 38))))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 40)
(@_root_.instOfNatNat
(nat_lit 40))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 85)
(@_root_.instOfNatNat
(nat_lit 85)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 45)
(@_root_.instOfNatNat
(nat_lit 45)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.wrapErrPayload
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 44)
(@_root_.instOfNatNat
(nat_lit 44))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 46)
(@_root_.instOfNatNat
(nat_lit 46)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 45)
(@_root_.instOfNatNat
(nat_lit 45))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Ty
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.errorUnion
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.void
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
shared_29
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn (u32) atomic.Value(u32)")
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.int
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 32)
(@_root_.instOfNatNat
(nat_lit 32))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 26)
(@_root_.instOfNatNat
(nat_lit 26))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.tuple
(@_root_.List.toArray
@_root_.Nat
(@_root_.List.cons
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.List.nil
@_root_.Nat))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.errorUnion
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn (Thread.SpawnConfig, struct { *atomics.WwCtx }) error{LockedMemoryLimitExceeded,OutOfMemory,SystemResources,ThreadQuotaExceeded,Unexpected}!Thread")
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.struct
"Thread.SpawnConfig"
"auto"
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"stack_size"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12))))
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"allocator"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat))))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.int
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 64)
(@_root_.instOfNatNat
(nat_lit 64))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.optional
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 27)
(@_root_.instOfNatNat
(nat_lit 27))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.thread
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.errorSet
(@_root_.Option.some
(@_root_.Array
@_root_.String)
(@_root_.List.toArray
@_root_.String
(@_root_.List.cons
@_root_.String
"LockedMemoryLimitExceeded"
(@_root_.List.cons
@_root_.String
"OutOfMemory"
(@_root_.List.cons
@_root_.String
"SystemResources"
(@_root_.List.cons
@_root_.String
"ThreadQuotaExceeded"
(@_root_.List.cons
@_root_.String
"Unexpected"
(@_root_.List.nil
@_root_.String)))))))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.errorSet
(@_root_.Option.some
(@_root_.Array
@_root_.String)
(@_root_.List.toArray
@_root_.String
(@_root_.List.cons
@_root_.String
"LockedMemoryLimitExceeded"
(@_root_.List.cons
@_root_.String
"OutOfMemory"
(@_root_.List.cons
@_root_.String
"SystemResources"
(@_root_.List.cons
@_root_.String
"ThreadQuotaExceeded"
(@_root_.List.cons
@_root_.String
"Unexpected"
(@_root_.List.nil
@_root_.String)))))))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.noreturn
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn (Thread) void")
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.enum
"builtin.AtomicOrder"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 29)
(@_root_.instOfNatNat
(nat_lit 29)))
@_root_.Bool.true
shared_8)
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 21)
(@_root_.instOfNatNat
(nat_lit 21))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 21)
(@_root_.instOfNatNat
(nat_lit 21))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.struct
"atomics.WwCtx"
"auto"
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"a"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"b"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat))))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.struct
"mem.Allocator"
"auto"
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"ptr"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 30)
(@_root_.instOfNatNat
(nat_lit 30))))
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"vtable"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 31)
(@_root_.instOfNatNat
(nat_lit 31))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat))))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.struct
"Thread.PosixThreadImpl"
"auto"
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"handle"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 32)
(@_root_.instOfNatNat
(nat_lit 32))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.int
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 33)
(@_root_.instOfNatNat
(nat_lit 33))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 34)
(@_root_.instOfNatNat
(nat_lit 34))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 35)
(@_root_.instOfNatNat
(nat_lit 35))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.opaque
"anyopaque")
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.struct
"mem.Allocator.VTable"
"auto"
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"alloc"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 36)
(@_root_.instOfNatNat
(nat_lit 36))))
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"resize"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 37)
(@_root_.instOfNatNat
(nat_lit 37))))
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"remap"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 38)
(@_root_.instOfNatNat
(nat_lit 38))))
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"free"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 39)
(@_root_.instOfNatNat
(nat_lit 39))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat))))))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.opaque
"c.pthread_t__opaque_1")
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 40)
(@_root_.instOfNatNat
(nat_lit 40))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 41)
(@_root_.instOfNatNat
(nat_lit 41))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 42)
(@_root_.instOfNatNat
(nat_lit 42))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 43)
(@_root_.instOfNatNat
(nat_lit 43))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn (*anyopaque, usize, mem.Alignment, usize) ?[*]u8")
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn (*anyopaque, []u8, mem.Alignment, usize, usize) bool")
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn (*anyopaque, []u8, mem.Alignment, usize, usize) ?[*]u8")
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn (*anyopaque, []u8, mem.Alignment, usize) void")
(@_root_.List.nil
@_root_.Air2Lean.Ty))))))))))))))))))))))))))))))))))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Layout
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_3
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_4
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_2
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_1
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_12
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_13
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_14
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_15
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_16
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_12
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_17
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_17
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_4
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_18
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_4
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_19
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_19
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_12
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_18
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_20
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_20
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_21
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_15
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_15
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_15
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_15
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.nil
@_root_.Air2Lean.Layout))))))))))))))))))))))))))))))))))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Global
(@_root_.List.nil
@_root_.Air2Lean.Global))
(@_root_.List.toArray
@_root_.Air2Lean.Identity.Record
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"atomics.twoPlusTwoW"
(@_root_.Option.some
@_root_.String
"root")
"atomics.twoPlusTwoW"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"atomic.Value(u32)"
(@_root_.Option.some
@_root_.String
"std")
"atomic.Value(u32)"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"Thread.SpawnConfig"
(@_root_.Option.some
@_root_.String
"std")
"Thread.SpawnConfig"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"Thread"
(@_root_.Option.some
@_root_.String
"std")
"Thread"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"builtin.AtomicOrder"
(@_root_.Option.some
@_root_.String
"std")
"builtin.AtomicOrder"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"atomics.WwCtx"
(@_root_.Option.some
@_root_.String
"root")
"atomics.WwCtx"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"mem.Allocator"
(@_root_.Option.some
@_root_.String
"std")
"mem.Allocator"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"Thread.PosixThreadImpl"
(@_root_.Option.some
@_root_.String
"std")
"Thread.PosixThreadImpl"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"mem.Allocator.VTable"
(@_root_.Option.some
@_root_.String
"std")
"mem.Allocator.VTable"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"c.pthread_t__opaque_1"
(@_root_.Option.some
@_root_.String
"std")
"c.pthread_t__opaque_1"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"atomic.Value(u32).init"
(@_root_.Option.some
@_root_.String
"std")
"atomic.Value(u32).init"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"atomic.Value(u32).init"
(@_root_.Option.some
@_root_.String
"std")
"atomic.Value(u32).init"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"Thread.spawn__anon_99d3205b4060"
(@_root_.Option.some
@_root_.String
"std")
"Thread.spawn__anon_99d3205b4060"
(@_root_.Option.some
@_root_.String
"99d3205b406005eae50a8752ddd93b9e877e462c5141b750df1604a17149eda8"))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"atomics.ww"
(@_root_.Option.some
@_root_.String
"root")
"atomics.ww"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"Thread.spawn__anon_99d3205b4060"
(@_root_.Option.some
@_root_.String
"std")
"Thread.spawn__anon_99d3205b4060"
(@_root_.Option.some
@_root_.String
"99d3205b406005eae50a8752ddd93b9e877e462c5141b750df1604a17149eda8"))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"atomics.ww"
(@_root_.Option.some
@_root_.String
"root")
"atomics.ww"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"Thread.join"
(@_root_.Option.some
@_root_.String
"std")
"Thread.join"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"Thread.join"
(@_root_.Option.some
@_root_.String
"std")
"Thread.join"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"Thread.join"
(@_root_.Option.some
@_root_.String
"std")
"Thread.join"
(@_root_.Option.none
@_root_.String))
(@_root_.List.nil
@_root_.Air2Lean.Identity.Record)))))))))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.ExternDecl
(@_root_.List.nil
@_root_.Air2Lean.ExternDecl))
(@_root_.Option.none
@_root_.Air2Lean.ExportDecl)
(@_root_.List.toArray
@_root_.Nat
(@_root_.List.nil
@_root_.Nat))
(@_root_.List.toArray
@_root_.String
(@_root_.List.cons
@_root_.String
"for_len"
(@_root_.List.cons
@_root_.String
"copy_len"
(@_root_.List.cons
@_root_.String
"slice_end"
(@_root_.List.cons
@_root_.String
"slice_sentinel"
(@_root_.List.cons
@_root_.String
"slice_nonnull"
(@_root_.List.nil
@_root_.String)))))))
(@_root_.List.toArray
@_root_.Air2Lean.ConstProjection
(@_root_.List.nil
@_root_.Air2Lean.ConstProjection))
(@_root_.List.toArray
@_root_.Air2Lean.FnSig
(@_root_.List.nil
@_root_.Air2Lean.FnSig))
@_root_.Air2Lean.IoModel.std
"macos"
(@_root_.Option.some
@_root_.String
"[\"0.16.0\",\"aarch64-macos.13.0...15.6-none\",\"none\",\"apple_m1\",[\"aes\",\"aggressive_fma\",\"alternate_sextload_cvt_f32_pattern\",\"altnzcv\",\"am\",\"arith_bcc_fusion\",\"arith_cbz_fusion\",\"ccdp\",\"ccidx\",\"ccpp\",\"complxnum\",\"contextidr_el2\",\"crc\",\"disable_latency_sched_heuristic\",\"dit\",\"dotprod\",\"el2vmsa\",\"el3\",\"flagm\",\"fp16fml\",\"fp_armv8\",\"fptoint\",\"fullfp16\",\"fuse_address\",\"fuse_aes\",\"fuse_arith_logic\",\"fuse_crypto_eor\",\"fuse_csel\",\"fuse_literals\",\"jsconv\",\"lor\",\"lse\",\"lse2\",\"mpam\",\"neon\",\"nv\",\"pan\",\"pan_rwv\",\"pauth\",\"perfmon\",\"predres\",\"ras\",\"rcpc\",\"rcpc_immo\",\"rdm\",\"sb\",\"sel2\",\"sha2\",\"sha3\",\"specrestrict\",\"ssbs\",\"store_pair_suppress\",\"tlb_rmi\",\"tracev8_4\",\"uaops\",\"v8_1a\",\"v8_2a\",\"v8_3a\",\"v8_4a\",\"v8a\",\"vh\",\"zcm_fpr64\",\"zcm_gpr64\",\"zcz\",\"zcz_gp\"],\"ReleaseSafe\",\"stage2_llvm\",true,\"static\"]")
(@_root_.Option.none
(@_root_.Array
@_root_.String))
(@_root_.List.toArray
@_root_.String
(@_root_.List.nil
@_root_.String))
(@_root_.List.toArray
@_root_.Air2Lean.AbiCall
(@_root_.List.nil
@_root_.Air2Lean.AbiCall))
shared_6
(@_root_.Air2Lean.NameBlocks.mk
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))))

noncomputable def source_10 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
shared_0
"atomics.ww"
(@_root_.List.toArray
@_root_.Nat
(@_root_.List.cons
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.List.nil
@_root_.Nat)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.arg
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.load
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.block
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"self")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"value")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 1)
(@_root_.instOfNat
(nat_lit 1)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"order")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.enumTag
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 1)
(@_root_.instOfNat
(nat_lit 1)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 20)
(@_root_.instOfNatNat
(nat_lit 20)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.atomicStore
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 1)
(@_root_.instOfNat
(nat_lit 1))))
@_root_.Air2Lean.AtomicOrder.monotonic))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
@_root_.Air2Lean.Val.void))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 21)
(@_root_.instOfNatNat
(nat_lit 21)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 22)
(@_root_.instOfNatNat
(nat_lit 22)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.load
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 23)
(@_root_.instOfNatNat
(nat_lit 23)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.block
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 24)
(@_root_.instOfNatNat
(nat_lit 24)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"self")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 25)
(@_root_.instOfNatNat
(nat_lit 25)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"value")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 2)
(@_root_.instOfNat
(nat_lit 2)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 26)
(@_root_.instOfNatNat
(nat_lit 26)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"order")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.enumTag
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 1)
(@_root_.instOfNat
(nat_lit 1)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 27)
(@_root_.instOfNatNat
(nat_lit 27)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.line
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.atomicStore
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10))))
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 2)
(@_root_.instOfNat
(nat_lit 2))))
@_root_.Air2Lean.AtomicOrder.monotonic))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
@_root_.Air2Lean.Val.void))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.Air2Lean.Op.ret
@_root_.Air2Lean.Val.void))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Ty
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.void
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.int
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 32)
(@_root_.instOfNatNat
(nat_lit 32))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.enum
"builtin.AtomicOrder"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13)))
@_root_.Bool.true
shared_8)
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.noreturn
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.struct
"atomics.WwCtx"
"auto"
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"a"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5))))
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"b"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat))))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
shared_23
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.int
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3))))
(@_root_.List.nil
@_root_.Air2Lean.Ty))))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Layout
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_3
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_4
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_1
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_18
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_4
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_19
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_2
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_18
(@_root_.List.nil
@_root_.Air2Lean.Layout))))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Global
(@_root_.List.nil
@_root_.Air2Lean.Global))
(@_root_.List.toArray
@_root_.Air2Lean.Identity.Record
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"atomics.ww"
(@_root_.Option.some
@_root_.String
"root")
"atomics.ww"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"builtin.AtomicOrder"
(@_root_.Option.some
@_root_.String
"std")
"builtin.AtomicOrder"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"atomics.WwCtx"
(@_root_.Option.some
@_root_.String
"root")
"atomics.WwCtx"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"atomic.Value(u32)"
(@_root_.Option.some
@_root_.String
"std")
"atomic.Value(u32)"
(@_root_.Option.none
@_root_.String))
(@_root_.List.nil
@_root_.Air2Lean.Identity.Record))))))
(@_root_.List.toArray
@_root_.Air2Lean.ExternDecl
(@_root_.List.nil
@_root_.Air2Lean.ExternDecl))
(@_root_.Option.none
@_root_.Air2Lean.ExportDecl)
(@_root_.List.toArray
@_root_.Nat
(@_root_.List.nil
@_root_.Nat))
(@_root_.List.toArray
@_root_.String
(@_root_.List.cons
@_root_.String
"for_len"
(@_root_.List.cons
@_root_.String
"copy_len"
(@_root_.List.cons
@_root_.String
"slice_end"
(@_root_.List.cons
@_root_.String
"slice_sentinel"
(@_root_.List.cons
@_root_.String
"slice_nonnull"
(@_root_.List.nil
@_root_.String)))))))
(@_root_.List.toArray
@_root_.Air2Lean.ConstProjection
(@_root_.List.nil
@_root_.Air2Lean.ConstProjection))
(@_root_.List.toArray
@_root_.Air2Lean.FnSig
(@_root_.List.nil
@_root_.Air2Lean.FnSig))
@_root_.Air2Lean.IoModel.std
"macos"
(@_root_.Option.some
@_root_.String
"[\"0.16.0\",\"aarch64-macos.13.0...15.6-none\",\"none\",\"apple_m1\",[\"aes\",\"aggressive_fma\",\"alternate_sextload_cvt_f32_pattern\",\"altnzcv\",\"am\",\"arith_bcc_fusion\",\"arith_cbz_fusion\",\"ccdp\",\"ccidx\",\"ccpp\",\"complxnum\",\"contextidr_el2\",\"crc\",\"disable_latency_sched_heuristic\",\"dit\",\"dotprod\",\"el2vmsa\",\"el3\",\"flagm\",\"fp16fml\",\"fp_armv8\",\"fptoint\",\"fullfp16\",\"fuse_address\",\"fuse_aes\",\"fuse_arith_logic\",\"fuse_crypto_eor\",\"fuse_csel\",\"fuse_literals\",\"jsconv\",\"lor\",\"lse\",\"lse2\",\"mpam\",\"neon\",\"nv\",\"pan\",\"pan_rwv\",\"pauth\",\"perfmon\",\"predres\",\"ras\",\"rcpc\",\"rcpc_immo\",\"rdm\",\"sb\",\"sel2\",\"sha2\",\"sha3\",\"specrestrict\",\"ssbs\",\"store_pair_suppress\",\"tlb_rmi\",\"tracev8_4\",\"uaops\",\"v8_1a\",\"v8_2a\",\"v8_3a\",\"v8_4a\",\"v8a\",\"vh\",\"zcm_fpr64\",\"zcm_gpr64\",\"zcz\",\"zcz_gp\"],\"ReleaseSafe\",\"stage2_llvm\",true,\"static\"]")
(@_root_.Option.none
(@_root_.Array
@_root_.String))
(@_root_.List.toArray
@_root_.String
(@_root_.List.nil
@_root_.String))
(@_root_.List.toArray
@_root_.Air2Lean.AbiCall
(@_root_.List.nil
@_root_.Air2Lean.AbiCall))
shared_6
(@_root_.Air2Lean.NameBlocks.mk
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))
(@_root_.List.toArray
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))))

/-- The complete original translation input, before certificate selection. -/
def program : _root_.Air2Lean.Program := { funcs := #[source_0, source_1, source_2, source_3, source_4, source_5, source_6, source_7, source_8, source_9, source_10], models := (@_root_.List.toArray
@_root_.Air2Lean.ModelBinding
(@_root_.List.nil
@_root_.Air2Lean.ModelBinding)) }

/-- The program has no registry model (`Sem.Models`). -/
instance : Models program := .empty rfl

/-- A number for each name that the step policies of `program` read (`Eval.nameCode`). -/
def policies_codes : List Nat :=
  [486420625662751974513405, 589207856008597519939606, 140046286618558749098089793, 34066219054437325652875475434, 161207532469266221725699751751725606723, 162628866129545746243915190251579393672, 36725056039843505268369794059900901325769, 36725056039843505336729677674468055402961, 38193507503113565910459817874519020412133, 2115598566920917161619326277014123023440841664, 47677775540697347230699057886132226143002727020409035, 10581840403153810832078194145112852653927888295196077908, 97743752473412419924330388680374621702382419620066728475980151974914957667, 101694180156663190054065545867990967289500003697999263035792672214206013585, 107635449437691379549365650655587516157668287216013891581512613615131168204, 107682056925439358831316065729719172897791312155468623572750410016332489329, 205014776712227492793427421357919856913719249821867182418466941331735280190, 6199957048817306120353294712975058044451404407761006981716159337152272210592062576905323022092485624645938320637927528064183367381]

theorem policies_row_0 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_0
    ⟨10, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_1 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_1
    ⟨4, true, true, false, false, [10, 16, 2], [5], [10, 16, 5, 2]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_2 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_2
    ⟨7, true, true, false, false, [10, 13, 2], [11], [10, 13, 11, 2]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_3 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_3
    ⟨5, true, true, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_4 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_4
    ⟨11, true, true, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_5 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_5
    ⟨3, true, true, false, false, [], [], [17]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_6 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_6
    ⟨0, true, true, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_7 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_7
    ⟨6, true, true, false, false, [10, 10, 14, 14, 2, 2, 2], [0, 0], [10, 10, 14, 0, 14, 0, 2, 2, 2]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_8 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_8
    ⟨8, true, true, false, false, [10, 15, 15, 2, 2, 2], [3, 3], [10, 15, 3, 15, 3, 2, 2, 2, 17, 17, 17]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_9 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_9
    ⟨9, true, true, false, false, [10, 10, 12, 12, 2, 2, 2], [1, 1], [10, 10, 12, 1, 12, 1, 2, 2, 2]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_10 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_10
    ⟨1, true, true, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

/-- The rows of the functions of `program`. -/
def policies_rows : List _root_.Air2Lean.Eval.Fn :=
  [⟨10, false, false, false, false, [], [], []⟩,
    ⟨4, true, true, false, false, [10, 16, 2], [5], [10, 16, 5, 2]⟩,
    ⟨7, true, true, false, false, [10, 13, 2], [11], [10, 13, 11, 2]⟩,
    ⟨5, true, true, false, false, [], [], []⟩,
    ⟨11, true, true, false, false, [], [], []⟩,
    ⟨3, true, true, false, false, [], [], [17]⟩,
    ⟨0, true, true, false, false, [], [], []⟩,
    ⟨6, true, true, false, false, [10, 10, 14, 14, 2, 2, 2], [0, 0], [10, 10, 14, 0, 14, 0, 2, 2, 2]⟩,
    ⟨8, true, true, false, false, [10, 15, 15, 2, 2, 2], [3, 3], [10, 15, 3, 15, 3, 2, 2, 2, 17, 17, 17]⟩,
    ⟨9, true, true, false, false, [10, 10, 12, 12, 2, 2, 2], [1, 1], [10, 10, 12, 1, 12, 1, 2, 2, 2]⟩,
    ⟨1, true, true, false, false, [], [], []⟩]

theorem policies_table : _root_.Air2Lean.Eval.policies policies_codes.length policies_rows [] [] =
    [⟨false, false, false⟩,
      ⟨true, false, false⟩,
      ⟨true, false, false⟩,
      ⟨true, false, false⟩,
      ⟨true, false, false⟩,
      ⟨true, false, false⟩,
      ⟨true, false, false⟩,
      ⟨true, false, false⟩,
      ⟨true, false, false⟩,
      ⟨true, false, false⟩,
      ⟨true, false, false⟩] :=
  _root_.Air2Lean.Eval.policies_of (by decide +kernel)

theorem policies_order : _root_.Air2Lean.Eval.increasing policies_codes = true := by decide +kernel

theorem policies_all : _root_.Air2Lean.Eval.Rows policies_codes (_root_.Air2Lean.Eval.refs program.funcs) program.funcs.toList policies_rows :=
  ⟨policies_row_0, policies_row_1, policies_row_2, policies_row_3, policies_row_4, policies_row_5, policies_row_6, policies_row_7, policies_row_8, policies_row_9, policies_row_10, trivial⟩

theorem policies_names : (program.funcs.toList.map (·.name)).Nodup :=
  _root_.Air2Lean.Eval.names_nodup policies_order policies_all (by decide +kernel)

theorem policies : program.tickPolicies =
    #[("atomic.Value(u32).init", { loop := false, entry := false, frame := false }),
      ("atomics.mpRelAcq", { loop := true, entry := false, frame := false }),
      ("atomics.mpRelaxed", { loop := true, entry := false, frame := false }),
      ("atomics.mpWriter", { loop := true, entry := false, frame := false }),
      ("atomics.mpWriterRelaxed", { loop := true, entry := false, frame := false }),
      ("atomics.push", { loop := true, entry := false, frame := false }),
      ("atomics.sb", { loop := true, entry := false, frame := false }),
      ("atomics.sbRelaxed", { loop := true, entry := false, frame := false }),
      ("atomics.stackPush", { loop := true, entry := false, frame := false }),
      ("atomics.twoPlusTwoW", { loop := true, entry := false, frame := false }),
      ("atomics.ww", { loop := true, entry := false, frame := false })] :=
  _root_.Air2Lean.Eval.tickPolicies_of policies_order rfl policies_all
    (by decide +kernel) (by decide +kernel) rfl policies_table

/-- The decoded canonical AIR of `atomic.Value(u32).init` in the original program. -/
def air_atomic_Value_u32_init : _root_.Air2Lean.Func := source_0

theorem lookup_atomic_Value_u32_init : program.lookup "atomic.Value(u32).init" = some air_atomic_Value_u32_init :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 0 rfl rfl
theorem tick_atomic_Value_u32_init : program.tickPolicy "atomic.Value(u32).init" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 0 rfl
theorem policy_atomic_Value_u32_init : program.ticked "atomic.Value(u32).init" = false := congrArg _root_.Air2Lean.TickPolicy.loop tick_atomic_Value_u32_init
theorem entry_atomic_Value_u32_init : program.entryTicked "atomic.Value(u32).init" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_atomic_Value_u32_init
theorem frame_atomic_Value_u32_init : program.framed "atomic.Value(u32).init" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_atomic_Value_u32_init

/-- The decoded canonical AIR of `atomics.mpRelAcq` in the original program. -/
def air_mpRelAcq : _root_.Air2Lean.Func := source_1

theorem lookup_mpRelAcq : program.lookup "atomics.mpRelAcq" = some air_mpRelAcq :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 1 rfl rfl
theorem tick_mpRelAcq : program.tickPolicy "atomics.mpRelAcq" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 1 rfl
theorem policy_mpRelAcq : program.ticked "atomics.mpRelAcq" = true := congrArg _root_.Air2Lean.TickPolicy.loop tick_mpRelAcq
theorem entry_mpRelAcq : program.entryTicked "atomics.mpRelAcq" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_mpRelAcq
theorem frame_mpRelAcq : program.framed "atomics.mpRelAcq" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_mpRelAcq

/-- The decoded canonical AIR of `atomics.mpRelaxed` in the original program. -/
def air_mpRelaxed : _root_.Air2Lean.Func := source_2

theorem lookup_mpRelaxed : program.lookup "atomics.mpRelaxed" = some air_mpRelaxed :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 2 rfl rfl
theorem tick_mpRelaxed : program.tickPolicy "atomics.mpRelaxed" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 2 rfl
theorem policy_mpRelaxed : program.ticked "atomics.mpRelaxed" = true := congrArg _root_.Air2Lean.TickPolicy.loop tick_mpRelaxed
theorem entry_mpRelaxed : program.entryTicked "atomics.mpRelaxed" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_mpRelaxed
theorem frame_mpRelaxed : program.framed "atomics.mpRelaxed" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_mpRelaxed

/-- The decoded canonical AIR of `atomics.mpWriter` in the original program. -/
def air_mpWriter : _root_.Air2Lean.Func := source_3

theorem lookup_mpWriter : program.lookup "atomics.mpWriter" = some air_mpWriter :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 3 rfl rfl
theorem tick_mpWriter : program.tickPolicy "atomics.mpWriter" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 3 rfl
theorem policy_mpWriter : program.ticked "atomics.mpWriter" = true := congrArg _root_.Air2Lean.TickPolicy.loop tick_mpWriter
theorem entry_mpWriter : program.entryTicked "atomics.mpWriter" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_mpWriter
theorem frame_mpWriter : program.framed "atomics.mpWriter" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_mpWriter

/-- The decoded canonical AIR of `atomics.mpWriterRelaxed` in the original program. -/
def air_mpWriterRelaxed : _root_.Air2Lean.Func := source_4

theorem lookup_mpWriterRelaxed : program.lookup "atomics.mpWriterRelaxed" = some air_mpWriterRelaxed :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 4 rfl rfl
theorem tick_mpWriterRelaxed : program.tickPolicy "atomics.mpWriterRelaxed" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 4 rfl
theorem policy_mpWriterRelaxed : program.ticked "atomics.mpWriterRelaxed" = true := congrArg _root_.Air2Lean.TickPolicy.loop tick_mpWriterRelaxed
theorem entry_mpWriterRelaxed : program.entryTicked "atomics.mpWriterRelaxed" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_mpWriterRelaxed
theorem frame_mpWriterRelaxed : program.framed "atomics.mpWriterRelaxed" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_mpWriterRelaxed

/-- The decoded canonical AIR of `atomics.push` in the original program. -/
def air_push : _root_.Air2Lean.Func := source_5

theorem lookup_push : program.lookup "atomics.push" = some air_push :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 5 rfl rfl
theorem tick_push : program.tickPolicy "atomics.push" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 5 rfl
theorem policy_push : program.ticked "atomics.push" = true := congrArg _root_.Air2Lean.TickPolicy.loop tick_push
theorem entry_push : program.entryTicked "atomics.push" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_push
theorem frame_push : program.framed "atomics.push" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_push

/-- The decoded canonical AIR of `atomics.sb` in the original program. -/
def air_sb : _root_.Air2Lean.Func := source_6

theorem lookup_sb : program.lookup "atomics.sb" = some air_sb :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 6 rfl rfl
theorem tick_sb : program.tickPolicy "atomics.sb" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 6 rfl
theorem policy_sb : program.ticked "atomics.sb" = true := congrArg _root_.Air2Lean.TickPolicy.loop tick_sb
theorem entry_sb : program.entryTicked "atomics.sb" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_sb
theorem frame_sb : program.framed "atomics.sb" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_sb

/-- The decoded canonical AIR of `atomics.sbRelaxed` in the original program. -/
def air_sbRelaxed : _root_.Air2Lean.Func := source_7

theorem lookup_sbRelaxed : program.lookup "atomics.sbRelaxed" = some air_sbRelaxed :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 7 rfl rfl
theorem tick_sbRelaxed : program.tickPolicy "atomics.sbRelaxed" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 7 rfl
theorem policy_sbRelaxed : program.ticked "atomics.sbRelaxed" = true := congrArg _root_.Air2Lean.TickPolicy.loop tick_sbRelaxed
theorem entry_sbRelaxed : program.entryTicked "atomics.sbRelaxed" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_sbRelaxed
theorem frame_sbRelaxed : program.framed "atomics.sbRelaxed" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_sbRelaxed

/-- The decoded canonical AIR of `atomics.stackPush` in the original program. -/
def air_stackPush : _root_.Air2Lean.Func := source_8

theorem lookup_stackPush : program.lookup "atomics.stackPush" = some air_stackPush :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 8 rfl rfl
theorem tick_stackPush : program.tickPolicy "atomics.stackPush" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 8 rfl
theorem policy_stackPush : program.ticked "atomics.stackPush" = true := congrArg _root_.Air2Lean.TickPolicy.loop tick_stackPush
theorem entry_stackPush : program.entryTicked "atomics.stackPush" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_stackPush
theorem frame_stackPush : program.framed "atomics.stackPush" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_stackPush

/-- The decoded canonical AIR of `atomics.twoPlusTwoW` in the original program. -/
def air_twoPlusTwoW : _root_.Air2Lean.Func := source_9

theorem lookup_twoPlusTwoW : program.lookup "atomics.twoPlusTwoW" = some air_twoPlusTwoW :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 9 rfl rfl
theorem tick_twoPlusTwoW : program.tickPolicy "atomics.twoPlusTwoW" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 9 rfl
theorem policy_twoPlusTwoW : program.ticked "atomics.twoPlusTwoW" = true := congrArg _root_.Air2Lean.TickPolicy.loop tick_twoPlusTwoW
theorem entry_twoPlusTwoW : program.entryTicked "atomics.twoPlusTwoW" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_twoPlusTwoW
theorem frame_twoPlusTwoW : program.framed "atomics.twoPlusTwoW" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_twoPlusTwoW

/-- The decoded canonical AIR of `atomics.ww` in the original program. -/
def air_ww : _root_.Air2Lean.Func := source_10

theorem lookup_ww : program.lookup "atomics.ww" = some air_ww :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 10 rfl rfl
theorem tick_ww : program.tickPolicy "atomics.ww" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 10 rfl
theorem policy_ww : program.ticked "atomics.ww" = true := congrArg _root_.Air2Lean.TickPolicy.loop tick_ww
theorem entry_ww : program.entryTicked "atomics.ww" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_ww
theorem frame_ww : program.framed "atomics.ww" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_ww

/-- struct `atomic.Value(u32)`: the aggregate of its fields' values, and the structure of an aggregate. -/
abbrev struct_atomic'Value!40!u32!41! : Type := Atomics.atomic_Value_u32
def struct_atomic'Value!40!u32!41!.enc (v : struct_atomic'Value!40!u32!41!) : Value := (.aggCons (Value.int false 32 v.raw) .aggNil)
def struct_atomic'Value!40!u32!41!.dec (v : Value) : struct_atomic'Value!40!u32!41! := { raw := (Value.toBV 32 v.first) }
attribute [local air_sem] struct_atomic'Value!40!u32!41!.enc struct_atomic'Value!40!u32!41!.dec

theorem air_atomic_Value_u32_init_name : air_atomic_Value_u32_init.name = "atomic.Value(u32).init" := rfl
theorem air_atomic_Value_u32_init_dialect : air_atomic_Value_u32_init.dialect = { version := Air2Lean.ZigVersion.v0_16_0, arch := "aarch64", os := "macos", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["aes", "aggressive_fma", "alternate_sextload_cvt_f32_pattern", "altnzcv", "am", "arith_bcc_fusion", "arith_cbz_fusion", "ccdp", "ccidx", "ccpp", "complxnum", "contextidr_el2", "crc", "disable_latency_sched_heuristic", "dit", "dotprod", "el2vmsa", "el3", "flagm", "fp16fml", "fp_armv8", "fptoint", "fullfp16", "fuse_address", "fuse_aes", "fuse_arith_logic", "fuse_crypto_eor", "fuse_csel", "fuse_literals", "jsconv", "lor", "lse", "lse2", "mpam", "neon", "nv", "pan", "pan_rwv", "pauth", "perfmon", "predres", "ras", "rcpc", "rcpc_immo", "rdm", "sb", "sel2", "sha2", "sha3", "specrestrict", "ssbs", "store_pair_suppress", "tlb_rmi", "tracev8_4", "uaops", "v8_1a", "v8_2a", "v8_3a", "v8_4a", "v8a", "vh", "zcm_fpr64", "zcm_gpr64", "zcz", "zcz_gp"], linkLibc := (some true), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_atomic_Value_u32_init_body : air_atomic_Value_u32_init.body =
  #[⟨0, 0, (.arg 0)⟩,
    ⟨5, 2, (.line 2)⟩,
    ⟨1, 3, .alloc⟩,
    ⟨2, 4, (.fieldPtr (.inst 1) 0)⟩,
    ⟨3, 2, (.store (.inst 2) (.inst 0))⟩,
    ⟨6, 2, (.line 2)⟩,
    ⟨4, 5, (.retLoad (.inst 1))⟩] := rfl
theorem air_atomic_Value_u32_init_types : air_atomic_Value_u32_init.types = #[(.int false 32), (.struct "atomic.Value(u32)" "extern" #[("raw", 0)]), .void, (.ptr "one" false 1), (.ptr "one" false 0), .noreturn] := rfl
theorem air_atomic_Value_u32_init_layouts : air_atomic_Value_u32_init.layouts = #[{ size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_atomic_Value_u32_init_params : air_atomic_Value_u32_init.params = #[0] := rfl
theorem air_atomic_Value_u32_init_abiCalls : air_atomic_Value_u32_init.abiCalls = #[] := (rfl)
theorem air_atomic_Value_u32_init_ioModel : air_atomic_Value_u32_init.ioModel = .std := rfl
attribute [local air_sem] air_atomic_Value_u32_init_name air_atomic_Value_u32_init_dialect air_atomic_Value_u32_init_body air_atomic_Value_u32_init_types air_atomic_Value_u32_init_layouts air_atomic_Value_u32_init_params air_atomic_Value_u32_init_abiCalls air_atomic_Value_u32_init_ioModel


theorem air_atomic_Value_u32_init_slots : slotsOf air_atomic_Value_u32_init = [] := slotsOf_flat 1 (by decide +kernel)
theorem air_atomic_Value_u32_init_reg1 : regAlloc air_atomic_Value_u32_init 1 3 = true := regAlloc_flat 1 (by decide +kernel)
attribute [local air_sem ↓] air_atomic_Value_u32_init_slots air_atomic_Value_u32_init_reg1
attribute [local air_sem] air_atomic_Value_u32_init_reg1

/-- struct `mem.Allocator`: the aggregate of its fields' values, and the structure of an aggregate. -/
abbrev struct_mem'Allocator : Type := Atomics.mem_Allocator
def struct_mem'Allocator.enc (v : struct_mem'Allocator) : Value := (.aggCons (Value.ptr v.ptr) (.aggCons (Value.ptr v.vtable) .aggNil))
def struct_mem'Allocator.dec (v : Value) : struct_mem'Allocator := { ptr := (Value.toPtr v.first), vtable := (Value.toPtr v.rest.first) }
attribute [local air_sem] struct_mem'Allocator.enc struct_mem'Allocator.dec

/-- struct `Thread.SpawnConfig`: the aggregate of its fields' values, and the structure of an aggregate. -/
abbrev struct_Thread'SpawnConfig : Type := Atomics.Thread_SpawnConfig
def struct_Thread'SpawnConfig.enc (v : struct_Thread'SpawnConfig) : Value := (.aggCons (Value.int false 64 v.stack_size) (.aggCons (Value.ofOpt (fun x => (struct_mem'Allocator.enc x)) v.allocator) .aggNil))
def struct_Thread'SpawnConfig.dec (v : Value) : struct_Thread'SpawnConfig := { stack_size := (Value.toBV 64 v.first), allocator := (Value.toOpt (fun x => (struct_mem'Allocator.dec x)) v.rest.first) }
attribute [local air_sem] struct_Thread'SpawnConfig.enc struct_Thread'SpawnConfig.dec

theorem air_mpRelAcq_name : air_mpRelAcq.name = "atomics.mpRelAcq" := rfl
theorem air_mpRelAcq_dialect : air_mpRelAcq.dialect = { version := Air2Lean.ZigVersion.v0_16_0, arch := "aarch64", os := "macos", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["aes", "aggressive_fma", "alternate_sextload_cvt_f32_pattern", "altnzcv", "am", "arith_bcc_fusion", "arith_cbz_fusion", "ccdp", "ccidx", "ccpp", "complxnum", "contextidr_el2", "crc", "disable_latency_sched_heuristic", "dit", "dotprod", "el2vmsa", "el3", "flagm", "fp16fml", "fp_armv8", "fptoint", "fullfp16", "fuse_address", "fuse_aes", "fuse_arith_logic", "fuse_crypto_eor", "fuse_csel", "fuse_literals", "jsconv", "lor", "lse", "lse2", "mpam", "neon", "nv", "pan", "pan_rwv", "pauth", "perfmon", "predres", "ras", "rcpc", "rcpc_immo", "rdm", "sb", "sel2", "sha2", "sha3", "specrestrict", "ssbs", "store_pair_suppress", "tlb_rmi", "tracev8_4", "uaops", "v8_1a", "v8_2a", "v8_3a", "v8_4a", "v8a", "vh", "zcm_fpr64", "zcm_gpr64", "zcz", "zcz_gp"], linkLibc := (some true), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_mpRelAcq_body : air_mpRelAcq.body =
  #[⟨31, 1, (.line 2)⟩,
    ⟨0, 2, .alloc⟩,
    ⟨1, 1, (.store (.inst 0) (.int 3 (0 : Int)))⟩,
    ⟨32, 1, (.dbg (some "data") (some (.inst 0)))⟩,
    ⟨33, 1, (.line 3)⟩,
    ⟨2, 4, .alloc⟩,
    ⟨34, 1, (.line 3)⟩,
    ⟨3, 5, (.call (.func "atomic.Value(u32).init" false none) #[(.int 3 (0 : Int))])⟩,
    ⟨4, 1, (.store (.inst 2) (.inst 3))⟩,
    ⟨35, 1, (.dbg (some "flag") (some (.inst 2)))⟩,
    ⟨36, 1, (.line 4)⟩,
    ⟨5, 7, .alloc⟩,
    ⟨6, 8, (.fieldPtr (.inst 5) 0)⟩,
    ⟨7, 1, (.store (.inst 6) (.inst 0))⟩,
    ⟨8, 9, (.fieldPtr (.inst 5) 1)⟩,
    ⟨9, 1, (.store (.inst 8) (.inst 2))⟩,
    ⟨37, 1, (.dbg (some "c") (some (.inst 5)))⟩,
    ⟨38, 1, (.line 5)⟩,
    ⟨10, 10, (.aggregateInit #[(.inst 5)])⟩,
    ⟨39, 1, (.line 5)⟩,
    ⟨11, 11, (.call (.func "Thread.spawn__anon_ae7cf9c7699f" false (some "atomics.mpWriter")) #[(.agg 13 #[(.int 14 (16777216 : Int)), (.optNull 15)]), (.inst 10)])⟩,
    ⟨12, 16, (.try (.inst 11) #[⟨13, 17, (.errCode (.inst 11))⟩,
    ⟨40, 1, (.line 5)⟩,
    ⟨14, 18, (.bitcast false (.inst 13))⟩,
    ⟨15, 0, (.wrapErr (.inst 14))⟩,
    ⟨16, 19, (.ret (.inst 15))⟩])⟩,
    ⟨41, 1, (.dbg (some "h") (some (.inst 12)))⟩,
    ⟨42, 1, (.line 6)⟩,
    ⟨17, 3, (.block #[⟨43, 1, (.line 6)⟩,
    ⟨18, 22, (.bitcast false (.inst 2))⟩,
    ⟨44, 1, (.line 6)⟩,
    ⟨19, 3, (.block #[⟨45, 1, (.dbg (some "self") (some (.inst 18)))⟩,
    ⟨46, 1, (.dbg (some "order") (some (.enumTag 23 (2 : Int))))⟩,
    ⟨47, 1, (.line 2)⟩,
    ⟨20, 26, (.fieldPtr (.inst 18) 0)⟩,
    ⟨21, 3, (.atomicLoad (.inst 20) .acquire)⟩,
    ⟨48, 1, (.line 2)⟩,
    ⟨22, 19, (.br 19 (.inst 21))⟩])⟩,
    ⟨23, 27, (.cmp .eq (.inst 19) (.int 3 (1 : Int)))⟩,
    ⟨24, 19, (.condBr (.inst 23) #[⟨25, 3, (.load (.inst 0))⟩,
    ⟨26, 19, (.br 17 (.inst 25))⟩] #[⟨27, 19, (.br 17 (.int 3 (0 : Int)))⟩])⟩])⟩,
    ⟨49, 1, (.dbg (some "r") (some (.inst 17)))⟩,
    ⟨50, 1, (.line 7)⟩,
    ⟨51, 1, (.line 7)⟩,
    ⟨28, 1, (.call (.func "Thread.join" false none) #[(.inst 12)])⟩,
    ⟨52, 1, (.line 8)⟩,
    ⟨29, 0, (.wrapErrPayload (.inst 17))⟩,
    ⟨30, 19, (.ret (.inst 29))⟩] := rfl
theorem air_mpRelAcq_types : air_mpRelAcq.types = #[(.errorUnion 18 3), .void, (.ptr "one" false 3), (.int false 32), (.ptr "one" false 5), (.struct "atomic.Value(u32)" "extern" #[("raw", 3)]), (.other "fn (u32) atomic.Value(u32)"), (.ptr "one" false 29), (.ptr "one" false 2), (.ptr "one" false 4), (.tuple #[7]), (.errorUnion 17 16), (.other "fn (Thread.SpawnConfig, struct { *atomics.MpCtx }) error{LockedMemoryLimitExceeded,OutOfMemory,SystemResources,ThreadQuotaExceeded,Unexpected}!Thread"), (.struct "Thread.SpawnConfig" "auto" #[("stack_size", 14), ("allocator", 15)]), (.int false 64), (.optional 30), .thread, (.errorSet (some #["LockedMemoryLimitExceeded", "OutOfMemory", "SystemResources", "ThreadQuotaExceeded", "Unexpected"])), (.errorSet (some #["LockedMemoryLimitExceeded", "OutOfMemory", "SystemResources", "ThreadQuotaExceeded", "Unexpected"])), .noreturn, (.ptr "one" false 16), (.ptr "one" true 16), (.ptr "one" true 5), (.enum "builtin.AtomicOrder" 32 true #[("unordered", (0 : Int)), ("monotonic", (1 : Int)), ("acquire", (2 : Int)), ("release", (3 : Int)), ("acq_rel", (4 : Int)), ("seq_cst", (5 : Int))]), (.ptr "one" false 22), (.ptr "one" true 22), (.ptr "one" true 3), .bool, (.other "fn (Thread) void"), (.struct "atomics.MpCtx" "auto" #[("data", 2), ("flag", 4)]), (.struct "mem.Allocator" "auto" #[("ptr", 33), ("vtable", 34)]), (.struct "Thread.PosixThreadImpl" "auto" #[("handle", 35)]), (.int false 3), (.ptr "one" false 36), (.ptr "one" true 37), (.ptr "one" false 38), (.opaque "anyopaque"), (.struct "mem.Allocator.VTable" "auto" #[("alloc", 39), ("resize", 40), ("remap", 41), ("free", 42)]), (.opaque "c.pthread_t__opaque_1"), (.ptr "one" true 43), (.ptr "one" true 44), (.ptr "one" true 45), (.ptr "one" true 46), (.other "fn (*anyopaque, usize, mem.Alignment, usize) ?[*]u8"), (.other "fn (*anyopaque, []u8, mem.Alignment, usize, usize) bool"), (.other "fn (*anyopaque, []u8, mem.Alignment, usize, usize) ?[*]u8"), (.other "fn (*anyopaque, []u8, mem.Alignment, usize) void")] := rfl
theorem air_mpRelAcq_layouts : air_mpRelAcq.layouts = #[{ size := (some 8), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 16), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 32), align := (some 8), offsets := #[0, 8], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 24), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 2), align := (some 2), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 2), align := (some 2), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 16), align := (some 8), offsets := #[0, 8], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 16), align := (some 8), offsets := #[0, 8], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 1), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 1), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 32), align := (some 8), offsets := #[0, 8, 16, 24], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_mpRelAcq_params : air_mpRelAcq.params = #[] := rfl
theorem air_mpRelAcq_abiCalls : air_mpRelAcq.abiCalls = #[] := (rfl)
theorem air_mpRelAcq_ioModel : air_mpRelAcq.ioModel = .std := rfl
attribute [local air_sem] air_mpRelAcq_name air_mpRelAcq_dialect air_mpRelAcq_body air_mpRelAcq_types air_mpRelAcq_layouts air_mpRelAcq_params air_mpRelAcq_abiCalls air_mpRelAcq_ioModel

theorem air_mpRelAcq_typed5 (n : Nat) : Typed air_mpRelAcq (n + 2) 5 struct_atomic'Value!40!u32!41!.enc struct_atomic'Value!40!u32!41!.dec :=
  ((Typed.struct (f := air_mpRelAcq) (n := n + 1) (t := 5) (toFields := (fun v : struct_atomic'Value!40!u32!41! => (v.raw))) (ofFields := (fun t : (BitVec 32) => ({ raw := t } : struct_atomic'Value!40!u32!41!))) (fields := #[("raw", 3)]) rfl rfl (fun _ => rfl) (TypedFields.last (Typed.int (f := air_mpRelAcq) (n := n + 0) (t := 3) (s := false) (w := 32) rfl))) : _)
theorem air_mpRelAcq_stored5 (n : Nat) :
    Stored air_mpRelAcq.noBody (n + 2) 5 struct_atomic'Value!40!u32!41!.enc (inferInstance : Zig.Enc struct_atomic'Value!40!u32!41!) :=
  ((Stored.struct (f := air_mpRelAcq.noBody) (n := n + 1) (t := 5) (toFields := (fun v : struct_atomic'Value!40!u32!41! => (v.raw))) (ofFields := (fun t : (BitVec 32) => ({ raw := t } : struct_atomic'Value!40!u32!41!))) (fields := #[("raw", 3)]) (l := { size := (some 4), align := (some 4), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }) rfl rfl rfl rfl rfl rfl (fun _ => rfl) (StoredFields.last (Stored.int (f := air_mpRelAcq.noBody) (n := n + 0) (t := 3) (s := false) (w := 32) rfl rfl))) : _)
theorem air_mpRelAcq_store5 (p : Zig.Ptr) (al : Nat) (w : Value) (h : Encodes struct_atomic'Value!40!u32!41!.enc struct_atomic'Value!40!u32!41!.dec w) :
    storeEnc air_mpRelAcq (some 5) p al w = Zig.store al p (struct_atomic'Value!40!u32!41!.dec w) :=
  Stored.storeEnc (air_mpRelAcq_stored5 46) (encFor_dict rfl rfl rfl) (air_mpRelAcq_typed5 46) p al h
theorem air_mpRelAcq_storeUndef5 (p : Zig.Ptr) (al : Nat) : storeUndefEnc air_mpRelAcq 5 p al = Zig.storeUndef struct_atomic'Value!40!u32!41! al p :=
  Stored.storeUndefEnc (air_mpRelAcq_stored5 46) (encFor_dict rfl rfl rfl) p al
attribute [local air_sem ↓] air_mpRelAcq_store5 air_mpRelAcq_storeUndef5

theorem air_mpRelAcq_slots : slotsOf air_mpRelAcq = [(0, 4, 4), (2, 4, 4), (5, 16, 8)] := slotsOf_flat 3 (by decide +kernel)
theorem air_mpRelAcq_reg0 : regAlloc air_mpRelAcq 0 2 = false := regAlloc_flat 3 (by decide +kernel)
theorem air_mpRelAcq_copy0 : copyAlloc air_mpRelAcq 0 2 = false := copyAlloc_flat 3 (by decide +kernel)
theorem air_mpRelAcq_reg2 : regAlloc air_mpRelAcq 2 4 = false := regAlloc_flat 3 (by decide +kernel)
theorem air_mpRelAcq_copy2 : copyAlloc air_mpRelAcq 2 4 = false := copyAlloc_flat 3 (by decide +kernel)
theorem air_mpRelAcq_reg5 : regAlloc air_mpRelAcq 5 7 = false := regAlloc_flat 3 (by decide +kernel)
theorem air_mpRelAcq_copy5 : copyAlloc air_mpRelAcq 5 7 = false := copyAlloc_flat 3 (by decide +kernel)
attribute [local air_sem ↓] air_mpRelAcq_slots air_mpRelAcq_reg0 air_mpRelAcq_copy0 air_mpRelAcq_reg2 air_mpRelAcq_copy2 air_mpRelAcq_reg5 air_mpRelAcq_copy5
attribute [local air_sem] air_mpRelAcq_reg0 air_mpRelAcq_copy0 air_mpRelAcq_reg2 air_mpRelAcq_copy2 air_mpRelAcq_reg5 air_mpRelAcq_copy5

theorem air_mpRelaxed_name : air_mpRelaxed.name = "atomics.mpRelaxed" := rfl
theorem air_mpRelaxed_dialect : air_mpRelaxed.dialect = { version := Air2Lean.ZigVersion.v0_16_0, arch := "aarch64", os := "macos", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["aes", "aggressive_fma", "alternate_sextload_cvt_f32_pattern", "altnzcv", "am", "arith_bcc_fusion", "arith_cbz_fusion", "ccdp", "ccidx", "ccpp", "complxnum", "contextidr_el2", "crc", "disable_latency_sched_heuristic", "dit", "dotprod", "el2vmsa", "el3", "flagm", "fp16fml", "fp_armv8", "fptoint", "fullfp16", "fuse_address", "fuse_aes", "fuse_arith_logic", "fuse_crypto_eor", "fuse_csel", "fuse_literals", "jsconv", "lor", "lse", "lse2", "mpam", "neon", "nv", "pan", "pan_rwv", "pauth", "perfmon", "predres", "ras", "rcpc", "rcpc_immo", "rdm", "sb", "sel2", "sha2", "sha3", "specrestrict", "ssbs", "store_pair_suppress", "tlb_rmi", "tracev8_4", "uaops", "v8_1a", "v8_2a", "v8_3a", "v8_4a", "v8a", "vh", "zcm_fpr64", "zcm_gpr64", "zcz", "zcz_gp"], linkLibc := (some true), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_mpRelaxed_body : air_mpRelaxed.body =
  #[⟨31, 1, (.line 2)⟩,
    ⟨0, 2, .alloc⟩,
    ⟨1, 1, (.store (.inst 0) (.int 3 (0 : Int)))⟩,
    ⟨32, 1, (.dbg (some "data") (some (.inst 0)))⟩,
    ⟨33, 1, (.line 3)⟩,
    ⟨2, 4, .alloc⟩,
    ⟨34, 1, (.line 3)⟩,
    ⟨3, 5, (.call (.func "atomic.Value(u32).init" false none) #[(.int 3 (0 : Int))])⟩,
    ⟨4, 1, (.store (.inst 2) (.inst 3))⟩,
    ⟨35, 1, (.dbg (some "flag") (some (.inst 2)))⟩,
    ⟨36, 1, (.line 4)⟩,
    ⟨5, 7, .alloc⟩,
    ⟨6, 8, (.fieldPtr (.inst 5) 0)⟩,
    ⟨7, 1, (.store (.inst 6) (.inst 0))⟩,
    ⟨8, 9, (.fieldPtr (.inst 5) 1)⟩,
    ⟨9, 1, (.store (.inst 8) (.inst 2))⟩,
    ⟨37, 1, (.dbg (some "c") (some (.inst 5)))⟩,
    ⟨38, 1, (.line 5)⟩,
    ⟨10, 10, (.aggregateInit #[(.inst 5)])⟩,
    ⟨39, 1, (.line 5)⟩,
    ⟨11, 11, (.call (.func "Thread.spawn__anon_4c903273ea32" false (some "atomics.mpWriterRelaxed")) #[(.agg 13 #[(.int 14 (16777216 : Int)), (.optNull 15)]), (.inst 10)])⟩,
    ⟨12, 16, (.try (.inst 11) #[⟨13, 17, (.errCode (.inst 11))⟩,
    ⟨40, 1, (.line 5)⟩,
    ⟨14, 18, (.bitcast false (.inst 13))⟩,
    ⟨15, 0, (.wrapErr (.inst 14))⟩,
    ⟨16, 19, (.ret (.inst 15))⟩])⟩,
    ⟨41, 1, (.dbg (some "h") (some (.inst 12)))⟩,
    ⟨42, 1, (.line 6)⟩,
    ⟨17, 3, (.block #[⟨43, 1, (.line 6)⟩,
    ⟨18, 22, (.bitcast false (.inst 2))⟩,
    ⟨44, 1, (.line 6)⟩,
    ⟨19, 3, (.block #[⟨45, 1, (.dbg (some "self") (some (.inst 18)))⟩,
    ⟨46, 1, (.dbg (some "order") (some (.enumTag 23 (1 : Int))))⟩,
    ⟨47, 1, (.line 2)⟩,
    ⟨20, 26, (.fieldPtr (.inst 18) 0)⟩,
    ⟨21, 3, (.atomicLoad (.inst 20) .monotonic)⟩,
    ⟨48, 1, (.line 2)⟩,
    ⟨22, 19, (.br 19 (.inst 21))⟩])⟩,
    ⟨23, 27, (.cmp .eq (.inst 19) (.int 3 (1 : Int)))⟩,
    ⟨24, 19, (.condBr (.inst 23) #[⟨25, 3, (.load (.inst 0))⟩,
    ⟨26, 19, (.br 17 (.inst 25))⟩] #[⟨27, 19, (.br 17 (.int 3 (0 : Int)))⟩])⟩])⟩,
    ⟨49, 1, (.dbg (some "r") (some (.inst 17)))⟩,
    ⟨50, 1, (.line 7)⟩,
    ⟨51, 1, (.line 7)⟩,
    ⟨28, 1, (.call (.func "Thread.join" false none) #[(.inst 12)])⟩,
    ⟨52, 1, (.line 8)⟩,
    ⟨29, 0, (.wrapErrPayload (.inst 17))⟩,
    ⟨30, 19, (.ret (.inst 29))⟩] := rfl
theorem air_mpRelaxed_types : air_mpRelaxed.types = #[(.errorUnion 18 3), .void, (.ptr "one" false 3), (.int false 32), (.ptr "one" false 5), (.struct "atomic.Value(u32)" "extern" #[("raw", 3)]), (.other "fn (u32) atomic.Value(u32)"), (.ptr "one" false 29), (.ptr "one" false 2), (.ptr "one" false 4), (.tuple #[7]), (.errorUnion 17 16), (.other "fn (Thread.SpawnConfig, struct { *atomics.MpCtx }) error{LockedMemoryLimitExceeded,OutOfMemory,SystemResources,ThreadQuotaExceeded,Unexpected}!Thread"), (.struct "Thread.SpawnConfig" "auto" #[("stack_size", 14), ("allocator", 15)]), (.int false 64), (.optional 30), .thread, (.errorSet (some #["LockedMemoryLimitExceeded", "OutOfMemory", "SystemResources", "ThreadQuotaExceeded", "Unexpected"])), (.errorSet (some #["LockedMemoryLimitExceeded", "OutOfMemory", "SystemResources", "ThreadQuotaExceeded", "Unexpected"])), .noreturn, (.ptr "one" false 16), (.ptr "one" true 16), (.ptr "one" true 5), (.enum "builtin.AtomicOrder" 32 true #[("unordered", (0 : Int)), ("monotonic", (1 : Int)), ("acquire", (2 : Int)), ("release", (3 : Int)), ("acq_rel", (4 : Int)), ("seq_cst", (5 : Int))]), (.ptr "one" false 22), (.ptr "one" true 22), (.ptr "one" true 3), .bool, (.other "fn (Thread) void"), (.struct "atomics.MpCtx" "auto" #[("data", 2), ("flag", 4)]), (.struct "mem.Allocator" "auto" #[("ptr", 33), ("vtable", 34)]), (.struct "Thread.PosixThreadImpl" "auto" #[("handle", 35)]), (.int false 3), (.ptr "one" false 36), (.ptr "one" true 37), (.ptr "one" false 38), (.opaque "anyopaque"), (.struct "mem.Allocator.VTable" "auto" #[("alloc", 39), ("resize", 40), ("remap", 41), ("free", 42)]), (.opaque "c.pthread_t__opaque_1"), (.ptr "one" true 43), (.ptr "one" true 44), (.ptr "one" true 45), (.ptr "one" true 46), (.other "fn (*anyopaque, usize, mem.Alignment, usize) ?[*]u8"), (.other "fn (*anyopaque, []u8, mem.Alignment, usize, usize) bool"), (.other "fn (*anyopaque, []u8, mem.Alignment, usize, usize) ?[*]u8"), (.other "fn (*anyopaque, []u8, mem.Alignment, usize) void")] := rfl
theorem air_mpRelaxed_layouts : air_mpRelaxed.layouts = #[{ size := (some 8), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 16), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 32), align := (some 8), offsets := #[0, 8], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 24), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 2), align := (some 2), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 2), align := (some 2), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 16), align := (some 8), offsets := #[0, 8], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 16), align := (some 8), offsets := #[0, 8], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 1), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 1), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 32), align := (some 8), offsets := #[0, 8, 16, 24], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_mpRelaxed_params : air_mpRelaxed.params = #[] := rfl
theorem air_mpRelaxed_abiCalls : air_mpRelaxed.abiCalls = #[] := (rfl)
theorem air_mpRelaxed_ioModel : air_mpRelaxed.ioModel = .std := rfl
attribute [local air_sem] air_mpRelaxed_name air_mpRelaxed_dialect air_mpRelaxed_body air_mpRelaxed_types air_mpRelaxed_layouts air_mpRelaxed_params air_mpRelaxed_abiCalls air_mpRelaxed_ioModel

theorem air_mpRelaxed_typed5 (n : Nat) : Typed air_mpRelaxed (n + 2) 5 struct_atomic'Value!40!u32!41!.enc struct_atomic'Value!40!u32!41!.dec :=
  ((Typed.struct (f := air_mpRelaxed) (n := n + 1) (t := 5) (toFields := (fun v : struct_atomic'Value!40!u32!41! => (v.raw))) (ofFields := (fun t : (BitVec 32) => ({ raw := t } : struct_atomic'Value!40!u32!41!))) (fields := #[("raw", 3)]) rfl rfl (fun _ => rfl) (TypedFields.last (Typed.int (f := air_mpRelaxed) (n := n + 0) (t := 3) (s := false) (w := 32) rfl))) : _)
theorem air_mpRelaxed_stored5 (n : Nat) :
    Stored air_mpRelaxed.noBody (n + 2) 5 struct_atomic'Value!40!u32!41!.enc (inferInstance : Zig.Enc struct_atomic'Value!40!u32!41!) :=
  ((Stored.struct (f := air_mpRelaxed.noBody) (n := n + 1) (t := 5) (toFields := (fun v : struct_atomic'Value!40!u32!41! => (v.raw))) (ofFields := (fun t : (BitVec 32) => ({ raw := t } : struct_atomic'Value!40!u32!41!))) (fields := #[("raw", 3)]) (l := { size := (some 4), align := (some 4), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }) rfl rfl rfl rfl rfl rfl (fun _ => rfl) (StoredFields.last (Stored.int (f := air_mpRelaxed.noBody) (n := n + 0) (t := 3) (s := false) (w := 32) rfl rfl))) : _)
theorem air_mpRelaxed_store5 (p : Zig.Ptr) (al : Nat) (w : Value) (h : Encodes struct_atomic'Value!40!u32!41!.enc struct_atomic'Value!40!u32!41!.dec w) :
    storeEnc air_mpRelaxed (some 5) p al w = Zig.store al p (struct_atomic'Value!40!u32!41!.dec w) :=
  Stored.storeEnc (air_mpRelaxed_stored5 46) (encFor_dict rfl rfl rfl) (air_mpRelaxed_typed5 46) p al h
theorem air_mpRelaxed_storeUndef5 (p : Zig.Ptr) (al : Nat) : storeUndefEnc air_mpRelaxed 5 p al = Zig.storeUndef struct_atomic'Value!40!u32!41! al p :=
  Stored.storeUndefEnc (air_mpRelaxed_stored5 46) (encFor_dict rfl rfl rfl) p al
attribute [local air_sem ↓] air_mpRelaxed_store5 air_mpRelaxed_storeUndef5

theorem air_mpRelaxed_slots : slotsOf air_mpRelaxed = [(0, 4, 4), (2, 4, 4), (5, 16, 8)] := slotsOf_flat 3 (by decide +kernel)
theorem air_mpRelaxed_reg0 : regAlloc air_mpRelaxed 0 2 = false := regAlloc_flat 3 (by decide +kernel)
theorem air_mpRelaxed_copy0 : copyAlloc air_mpRelaxed 0 2 = false := copyAlloc_flat 3 (by decide +kernel)
theorem air_mpRelaxed_reg2 : regAlloc air_mpRelaxed 2 4 = false := regAlloc_flat 3 (by decide +kernel)
theorem air_mpRelaxed_copy2 : copyAlloc air_mpRelaxed 2 4 = false := copyAlloc_flat 3 (by decide +kernel)
theorem air_mpRelaxed_reg5 : regAlloc air_mpRelaxed 5 7 = false := regAlloc_flat 3 (by decide +kernel)
theorem air_mpRelaxed_copy5 : copyAlloc air_mpRelaxed 5 7 = false := copyAlloc_flat 3 (by decide +kernel)
attribute [local air_sem ↓] air_mpRelaxed_slots air_mpRelaxed_reg0 air_mpRelaxed_copy0 air_mpRelaxed_reg2 air_mpRelaxed_copy2 air_mpRelaxed_reg5 air_mpRelaxed_copy5
attribute [local air_sem] air_mpRelaxed_reg0 air_mpRelaxed_copy0 air_mpRelaxed_reg2 air_mpRelaxed_copy2 air_mpRelaxed_reg5 air_mpRelaxed_copy5

theorem air_mpWriter_slots : slotsOf air_mpWriter = [] := slotsOf_flat 2 (by decide +kernel)
attribute [local air_sem ↓] air_mpWriter_slots

theorem air_mpWriterRelaxed_slots : slotsOf air_mpWriterRelaxed = [] := slotsOf_flat 2 (by decide +kernel)
attribute [local air_sem ↓] air_mpWriterRelaxed_slots

theorem air_push_name : air_push.name = "atomics.push" := rfl
theorem air_push_dialect : air_push.dialect = { version := Air2Lean.ZigVersion.v0_16_0, arch := "aarch64", os := "macos", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["aes", "aggressive_fma", "alternate_sextload_cvt_f32_pattern", "altnzcv", "am", "arith_bcc_fusion", "arith_cbz_fusion", "ccdp", "ccidx", "ccpp", "complxnum", "contextidr_el2", "crc", "disable_latency_sched_heuristic", "dit", "dotprod", "el2vmsa", "el3", "flagm", "fp16fml", "fp_armv8", "fptoint", "fullfp16", "fuse_address", "fuse_aes", "fuse_arith_logic", "fuse_crypto_eor", "fuse_csel", "fuse_literals", "jsconv", "lor", "lse", "lse2", "mpam", "neon", "nv", "pan", "pan_rwv", "pauth", "perfmon", "predres", "ras", "rcpc", "rcpc_immo", "rdm", "sb", "sel2", "sha2", "sha3", "specrestrict", "ssbs", "store_pair_suppress", "tlb_rmi", "tracev8_4", "uaops", "v8_1a", "v8_2a", "v8_3a", "v8_4a", "v8a", "vh", "zcm_fpr64", "zcm_gpr64", "zcz", "zcz_gp"], linkLibc := (some true), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_push_body : air_push.body =
  #[⟨0, 0, (.arg 0)⟩,
    ⟨47, 1, (.line 2)⟩,
    ⟨1, 4, .alloc⟩,
    ⟨48, 1, (.line 2)⟩,
    ⟨2, 5, (.fieldPtr (.inst 0) 0)⟩,
    ⟨49, 1, (.line 2)⟩,
    ⟨3, 6, (.load (.inst 2))⟩,
    ⟨4, 7, (.fieldPtr (.inst 3) 0)⟩,
    ⟨50, 1, (.line 2)⟩,
    ⟨5, 8, (.bitcast false (.inst 4))⟩,
    ⟨51, 1, (.line 2)⟩,
    ⟨6, 9, (.block #[⟨52, 1, (.dbg (some "self") (some (.inst 5)))⟩,
    ⟨53, 1, (.dbg (some "order") (some (.enumTag 10 (1 : Int))))⟩,
    ⟨54, 1, (.line 2)⟩,
    ⟨7, 13, (.fieldPtr (.inst 5) 0)⟩,
    ⟨8, 9, (.atomicLoad (.inst 7) .monotonic)⟩,
    ⟨55, 1, (.line 2)⟩,
    ⟨9, 14, (.br 6 (.inst 8))⟩])⟩,
    ⟨10, 1, (.store (.inst 1) (.inst 6))⟩,
    ⟨56, 1, (.dbg (some "h") (some (.inst 1)))⟩,
    ⟨11, 1, (.block #[⟨12, 14, (.loop #[⟨57, 1, (.line 3)⟩,
    ⟨58, 1, (.line 4)⟩,
    ⟨13, 5, (.fieldPtr (.inst 0) 0)⟩,
    ⟨59, 1, (.line 4)⟩,
    ⟨14, 6, (.load (.inst 13))⟩,
    ⟨15, 15, (.fieldPtr (.inst 14) 1)⟩,
    ⟨60, 1, (.line 4)⟩,
    ⟨16, 4, (.fieldPtr (.inst 0) 1)⟩,
    ⟨17, 9, (.load (.inst 16))⟩,
    ⟨61, 1, (.line 4)⟩,
    ⟨18, 16, (.intCast false (.inst 17))⟩,
    ⟨19, 17, (.cmp .lt (.inst 18) (.int 16 (3 : Int)))⟩,
    ⟨20, 1, (.block #[⟨21, 14, (.condBr (.inst 19) #[⟨22, 14, (.br 20 .void)⟩] #[⟨23, 14, (.call (.func "debug.FullPanic((function 'defaultPanic')).outOfBounds" true none) #[(.inst 18), (.int 16 (3 : Int))])⟩,
    ⟨24, 14, .unreach⟩])⟩])⟩,
    ⟨25, 4, (.elemPtr (.inst 15) (.inst 18))⟩,
    ⟨26, 9, (.load (.inst 1))⟩,
    ⟨27, 1, (.store (.inst 25) (.inst 26))⟩,
    ⟨62, 1, (.line 5)⟩,
    ⟨28, 9, (.block #[⟨63, 1, (.line 5)⟩,
    ⟨29, 5, (.fieldPtr (.inst 0) 0)⟩,
    ⟨64, 1, (.line 5)⟩,
    ⟨30, 6, (.load (.inst 29))⟩,
    ⟨31, 7, (.fieldPtr (.inst 30) 0)⟩,
    ⟨65, 1, (.line 5)⟩,
    ⟨32, 9, (.load (.inst 1))⟩,
    ⟨66, 1, (.line 5)⟩,
    ⟨33, 4, (.fieldPtr (.inst 0) 1)⟩,
    ⟨34, 9, (.load (.inst 33))⟩,
    ⟨67, 1, (.line 5)⟩,
    ⟨35, 19, (.block #[⟨68, 1, (.dbg (some "self") (some (.inst 31)))⟩,
    ⟨69, 1, (.dbg (some "expected_value") (some (.inst 32)))⟩,
    ⟨70, 1, (.dbg (some "new_value") (some (.inst 34)))⟩,
    ⟨71, 1, (.dbg (some "success_order") (some (.enumTag 10 (3 : Int))))⟩,
    ⟨72, 1, (.dbg (some "fail_order") (some (.enumTag 10 (1 : Int))))⟩,
    ⟨73, 1, (.line 8)⟩,
    ⟨36, 4, (.fieldPtr (.inst 31) 0)⟩,
    ⟨37, 19, (.cmpxchg true (.inst 36) (.inst 32) (.inst 34) .release .monotonic)⟩,
    ⟨74, 1, (.line 8)⟩,
    ⟨38, 14, (.br 35 (.inst 37))⟩])⟩,
    ⟨39, 17, (.isNonNull (.inst 35))⟩,
    ⟨40, 14, (.condBr (.inst 39) #[⟨41, 9, (.optPayload (.inst 35))⟩,
    ⟨42, 14, (.br 28 (.inst 41))⟩] #[⟨43, 14, (.br 11 .void)⟩])⟩])⟩,
    ⟨44, 1, (.store (.inst 1) (.inst 28))⟩,
    ⟨75, 1, (.line 6)⟩,
    ⟨76, 1, (.dbg none none)⟩,
    ⟨45, 14, (.repeat 12)⟩])⟩])⟩,
    ⟨46, 14, (.ret .void)⟩] := rfl
theorem air_push_types : air_push.types = #[(.ptr "one" false 22), .void, (.ptr "one" false 0), (.ptr "one" true 0), (.ptr "one" false 9), (.ptr "one" false 6), (.ptr "one" false 23), (.ptr "one" false 24), (.ptr "one" true 24), (.int false 32), (.enum "builtin.AtomicOrder" 25 true #[("unordered", (0 : Int)), ("monotonic", (1 : Int)), ("acquire", (2 : Int)), ("release", (3 : Int)), ("acq_rel", (4 : Int)), ("seq_cst", (5 : Int))]), (.ptr "one" false 8), (.ptr "one" true 8), (.ptr "one" true 9), .noreturn, (.ptr "one" false 26), (.int false 64), .bool, (.other "fn (usize, usize) noreturn"), (.optional 9), (.ptr "one" false 7), (.ptr "one" true 7), (.struct "atomics.PushCtx" "auto" #[("s", 6), ("node", 9)]), (.struct "atomics.Stack" "auto" #[("head", 24), ("next", 26)]), (.struct "atomic.Value(u32)" "extern" #[("raw", 9)]), (.int false 3), (.array 3 9 false)] := rfl
theorem air_push_layouts : air_push.layouts = #[{ size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 16), align := (some 8), offsets := #[0, 8], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 16), align := (some 4), offsets := #[0, 4], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 12), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_push_params : air_push.params = #[0] := rfl
theorem air_push_abiCalls : air_push.abiCalls = #[] := (rfl)
theorem air_push_ioModel : air_push.ioModel = .std := rfl
attribute [local air_sem] air_push_name air_push_dialect air_push_body air_push_types air_push_layouts air_push_params air_push_abiCalls air_push_ioModel


theorem air_push_slots : slotsOf air_push = [] := slotsOf_flat 5 (by decide +kernel)
theorem air_push_reg1 : regAlloc air_push 1 4 = true := regAlloc_flat 5 (by decide +kernel)
attribute [local air_sem ↓] air_push_slots air_push_reg1
attribute [local air_sem] air_push_reg1

theorem air_sb_slots : slotsOf air_sb = [] := slotsOf_flat 2 (by decide +kernel)
attribute [local air_sem ↓] air_sb_slots

theorem air_sbRelaxed_name : air_sbRelaxed.name = "atomics.sbRelaxed" := rfl
theorem air_sbRelaxed_dialect : air_sbRelaxed.dialect = { version := Air2Lean.ZigVersion.v0_16_0, arch := "aarch64", os := "macos", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["aes", "aggressive_fma", "alternate_sextload_cvt_f32_pattern", "altnzcv", "am", "arith_bcc_fusion", "arith_cbz_fusion", "ccdp", "ccidx", "ccpp", "complxnum", "contextidr_el2", "crc", "disable_latency_sched_heuristic", "dit", "dotprod", "el2vmsa", "el3", "flagm", "fp16fml", "fp_armv8", "fptoint", "fullfp16", "fuse_address", "fuse_aes", "fuse_arith_logic", "fuse_crypto_eor", "fuse_csel", "fuse_literals", "jsconv", "lor", "lse", "lse2", "mpam", "neon", "nv", "pan", "pan_rwv", "pauth", "perfmon", "predres", "ras", "rcpc", "rcpc_immo", "rdm", "sb", "sel2", "sha2", "sha3", "specrestrict", "ssbs", "store_pair_suppress", "tlb_rmi", "tracev8_4", "uaops", "v8_1a", "v8_2a", "v8_3a", "v8_4a", "v8a", "vh", "zcm_fpr64", "zcm_gpr64", "zcz", "zcz_gp"], linkLibc := (some true), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_sbRelaxed_body : air_sbRelaxed.body =
  #[⟨47, 1, (.line 2)⟩,
    ⟨0, 2, .alloc⟩,
    ⟨48, 1, (.line 2)⟩,
    ⟨1, 3, (.call (.func "atomic.Value(u32).init" false none) #[(.int 5 (0 : Int))])⟩,
    ⟨2, 1, (.store (.inst 0) (.inst 1))⟩,
    ⟨49, 1, (.dbg (some "x") (some (.inst 0)))⟩,
    ⟨50, 1, (.line 3)⟩,
    ⟨3, 2, .alloc⟩,
    ⟨51, 1, (.line 3)⟩,
    ⟨4, 3, (.call (.func "atomic.Value(u32).init" false none) #[(.int 5 (0 : Int))])⟩,
    ⟨5, 1, (.store (.inst 3) (.inst 4))⟩,
    ⟨52, 1, (.dbg (some "y") (some (.inst 3)))⟩,
    ⟨53, 1, (.line 4)⟩,
    ⟨6, 6, .alloc⟩,
    ⟨7, 1, (.store (.inst 6) (.int 5 (0 : Int)))⟩,
    ⟨54, 1, (.dbg (some "r1") (some (.inst 6)))⟩,
    ⟨55, 1, (.line 5)⟩,
    ⟨8, 6, .alloc⟩,
    ⟨9, 1, (.store (.inst 8) (.int 5 (0 : Int)))⟩,
    ⟨56, 1, (.dbg (some "r2") (some (.inst 8)))⟩,
    ⟨57, 1, (.line 6)⟩,
    ⟨10, 7, .alloc⟩,
    ⟨11, 8, (.fieldPtr (.inst 10) 0)⟩,
    ⟨12, 1, (.store (.inst 11) (.inst 0))⟩,
    ⟨13, 8, (.fieldPtr (.inst 10) 1)⟩,
    ⟨14, 1, (.store (.inst 13) (.inst 3))⟩,
    ⟨15, 9, (.fieldPtr (.inst 10) 2)⟩,
    ⟨16, 1, (.store (.inst 15) (.inst 6))⟩,
    ⟨58, 1, (.dbg (some "c1") (some (.inst 10)))⟩,
    ⟨59, 1, (.line 7)⟩,
    ⟨17, 7, .alloc⟩,
    ⟨18, 8, (.fieldPtr (.inst 17) 0)⟩,
    ⟨19, 1, (.store (.inst 18) (.inst 3))⟩,
    ⟨20, 8, (.fieldPtr (.inst 17) 1)⟩,
    ⟨21, 1, (.store (.inst 20) (.inst 0))⟩,
    ⟨22, 9, (.fieldPtr (.inst 17) 2)⟩,
    ⟨23, 1, (.store (.inst 22) (.inst 8))⟩,
    ⟨60, 1, (.dbg (some "c2") (some (.inst 17)))⟩,
    ⟨61, 1, (.line 8)⟩,
    ⟨24, 10, (.aggregateInit #[(.inst 10)])⟩,
    ⟨62, 1, (.line 8)⟩,
    ⟨25, 11, (.call (.func "Thread.spawn__anon_f596b82cf015" false (some "atomics.sb")) #[(.agg 13 #[(.int 14 (16777216 : Int)), (.optNull 15)]), (.inst 24)])⟩,
    ⟨26, 16, (.try (.inst 25) #[⟨27, 17, (.errCode (.inst 25))⟩,
    ⟨63, 1, (.line 8)⟩,
    ⟨28, 18, (.bitcast false (.inst 27))⟩,
    ⟨29, 0, (.wrapErr (.inst 28))⟩,
    ⟨30, 19, (.ret (.inst 29))⟩])⟩,
    ⟨64, 1, (.dbg (some "h1") (some (.inst 26)))⟩,
    ⟨65, 1, (.line 10)⟩,
    ⟨31, 10, (.aggregateInit #[(.inst 17)])⟩,
    ⟨66, 1, (.line 10)⟩,
    ⟨32, 11, (.call (.func "Thread.spawn__anon_f596b82cf015" false (some "atomics.sb")) #[(.agg 13 #[(.int 14 (16777216 : Int)), (.optNull 15)]), (.inst 31)])⟩,
    ⟨33, 16, (.try (.inst 32) #[⟨34, 17, (.errCode (.inst 32))⟩,
    ⟨67, 1, (.line 9)⟩,
    ⟨68, 1, (.line 9)⟩,
    ⟨35, 1, (.call (.func "Thread.join" false none) #[(.inst 26)])⟩,
    ⟨69, 1, (.line 10)⟩,
    ⟨36, 18, (.bitcast false (.inst 34))⟩,
    ⟨37, 0, (.wrapErr (.inst 36))⟩,
    ⟨38, 19, (.ret (.inst 37))⟩])⟩,
    ⟨70, 1, (.dbg (some "h2") (some (.inst 33)))⟩,
    ⟨71, 1, (.line 11)⟩,
    ⟨72, 1, (.line 11)⟩,
    ⟨39, 1, (.call (.func "Thread.join" false none) #[(.inst 26)])⟩,
    ⟨73, 1, (.line 12)⟩,
    ⟨74, 1, (.line 12)⟩,
    ⟨40, 1, (.call (.func "Thread.join" false none) #[(.inst 33)])⟩,
    ⟨75, 1, (.line 13)⟩,
    ⟨41, 5, (.load (.inst 6))⟩,
    ⟨42, 5, (.load (.inst 8))⟩,
    ⟨76, 1, (.line 13)⟩,
    ⟨43, 5, (.shift .shl (.inst 42) (.int 23 (1 : Int)))⟩,
    ⟨44, 5, (.bit .or (.inst 41) (.inst 43))⟩,
    ⟨77, 1, (.line 13)⟩,
    ⟨45, 0, (.wrapErrPayload (.inst 44))⟩,
    ⟨46, 19, (.ret (.inst 45))⟩] := rfl
theorem air_sbRelaxed_types : air_sbRelaxed.types = #[(.errorUnion 18 5), .void, (.ptr "one" false 3), (.struct "atomic.Value(u32)" "extern" #[("raw", 5)]), (.other "fn (u32) atomic.Value(u32)"), (.int false 32), (.ptr "one" false 5), (.ptr "one" false 24), (.ptr "one" false 2), (.ptr "one" false 6), (.tuple #[7]), (.errorUnion 17 16), (.other "fn (Thread.SpawnConfig, struct { *atomics.SbCtx }) error{LockedMemoryLimitExceeded,OutOfMemory,SystemResources,ThreadQuotaExceeded,Unexpected}!Thread"), (.struct "Thread.SpawnConfig" "auto" #[("stack_size", 14), ("allocator", 15)]), (.int false 64), (.optional 25), .thread, (.errorSet (some #["LockedMemoryLimitExceeded", "OutOfMemory", "SystemResources", "ThreadQuotaExceeded", "Unexpected"])), (.errorSet (some #["LockedMemoryLimitExceeded", "OutOfMemory", "SystemResources", "ThreadQuotaExceeded", "Unexpected"])), .noreturn, (.ptr "one" false 16), (.ptr "one" true 16), (.other "fn (Thread) void"), (.int false 5), (.struct "atomics.SbCtx" "auto" #[("mine", 2), ("other", 2), ("out", 6)]), (.struct "mem.Allocator" "auto" #[("ptr", 27), ("vtable", 28)]), (.struct "Thread.PosixThreadImpl" "auto" #[("handle", 29)]), (.ptr "one" false 30), (.ptr "one" true 31), (.ptr "one" false 32), (.opaque "anyopaque"), (.struct "mem.Allocator.VTable" "auto" #[("alloc", 33), ("resize", 34), ("remap", 35), ("free", 36)]), (.opaque "c.pthread_t__opaque_1"), (.ptr "one" true 37), (.ptr "one" true 38), (.ptr "one" true 39), (.ptr "one" true 40), (.other "fn (*anyopaque, usize, mem.Alignment, usize) ?[*]u8"), (.other "fn (*anyopaque, []u8, mem.Alignment, usize, usize) bool"), (.other "fn (*anyopaque, []u8, mem.Alignment, usize, usize) ?[*]u8"), (.other "fn (*anyopaque, []u8, mem.Alignment, usize) void")] := rfl
theorem air_sbRelaxed_layouts : air_sbRelaxed.layouts = #[{ size := (some 8), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 16), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 32), align := (some 8), offsets := #[0, 8], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 24), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 2), align := (some 2), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 2), align := (some 2), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 24), align := (some 8), offsets := #[0, 8, 16], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 16), align := (some 8), offsets := #[0, 8], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 1), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 1), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 32), align := (some 8), offsets := #[0, 8, 16, 24], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_sbRelaxed_params : air_sbRelaxed.params = #[] := rfl
theorem air_sbRelaxed_abiCalls : air_sbRelaxed.abiCalls = #[] := (rfl)
theorem air_sbRelaxed_ioModel : air_sbRelaxed.ioModel = .std := rfl
attribute [local air_sem] air_sbRelaxed_name air_sbRelaxed_dialect air_sbRelaxed_body air_sbRelaxed_types air_sbRelaxed_layouts air_sbRelaxed_params air_sbRelaxed_abiCalls air_sbRelaxed_ioModel

theorem air_sbRelaxed_typed3 (n : Nat) : Typed air_sbRelaxed (n + 2) 3 struct_atomic'Value!40!u32!41!.enc struct_atomic'Value!40!u32!41!.dec :=
  ((Typed.struct (f := air_sbRelaxed) (n := n + 1) (t := 3) (toFields := (fun v : struct_atomic'Value!40!u32!41! => (v.raw))) (ofFields := (fun t : (BitVec 32) => ({ raw := t } : struct_atomic'Value!40!u32!41!))) (fields := #[("raw", 5)]) rfl rfl (fun _ => rfl) (TypedFields.last (Typed.int (f := air_sbRelaxed) (n := n + 0) (t := 5) (s := false) (w := 32) rfl))) : _)
theorem air_sbRelaxed_stored3 (n : Nat) :
    Stored air_sbRelaxed.noBody (n + 2) 3 struct_atomic'Value!40!u32!41!.enc (inferInstance : Zig.Enc struct_atomic'Value!40!u32!41!) :=
  ((Stored.struct (f := air_sbRelaxed.noBody) (n := n + 1) (t := 3) (toFields := (fun v : struct_atomic'Value!40!u32!41! => (v.raw))) (ofFields := (fun t : (BitVec 32) => ({ raw := t } : struct_atomic'Value!40!u32!41!))) (fields := #[("raw", 5)]) (l := { size := (some 4), align := (some 4), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }) rfl rfl rfl rfl rfl rfl (fun _ => rfl) (StoredFields.last (Stored.int (f := air_sbRelaxed.noBody) (n := n + 0) (t := 5) (s := false) (w := 32) rfl rfl))) : _)
theorem air_sbRelaxed_store3 (p : Zig.Ptr) (al : Nat) (w : Value) (h : Encodes struct_atomic'Value!40!u32!41!.enc struct_atomic'Value!40!u32!41!.dec w) :
    storeEnc air_sbRelaxed (some 3) p al w = Zig.store al p (struct_atomic'Value!40!u32!41!.dec w) :=
  Stored.storeEnc (air_sbRelaxed_stored3 40) (encFor_dict rfl rfl rfl) (air_sbRelaxed_typed3 40) p al h
theorem air_sbRelaxed_storeUndef3 (p : Zig.Ptr) (al : Nat) : storeUndefEnc air_sbRelaxed 3 p al = Zig.storeUndef struct_atomic'Value!40!u32!41! al p :=
  Stored.storeUndefEnc (air_sbRelaxed_stored3 40) (encFor_dict rfl rfl rfl) p al
attribute [local air_sem ↓] air_sbRelaxed_store3 air_sbRelaxed_storeUndef3

theorem air_sbRelaxed_slots : slotsOf air_sbRelaxed = [(0, 4, 4), (3, 4, 4), (6, 4, 4), (8, 4, 4), (10, 24, 8), (17, 24, 8)] := slotsOf_flat 2 (by decide +kernel)
theorem air_sbRelaxed_reg0 : regAlloc air_sbRelaxed 0 2 = false := regAlloc_flat 2 (by decide +kernel)
theorem air_sbRelaxed_copy0 : copyAlloc air_sbRelaxed 0 2 = false := copyAlloc_flat 2 (by decide +kernel)
theorem air_sbRelaxed_reg3 : regAlloc air_sbRelaxed 3 2 = false := regAlloc_flat 2 (by decide +kernel)
theorem air_sbRelaxed_copy3 : copyAlloc air_sbRelaxed 3 2 = false := copyAlloc_flat 2 (by decide +kernel)
theorem air_sbRelaxed_reg6 : regAlloc air_sbRelaxed 6 6 = false := regAlloc_flat 2 (by decide +kernel)
theorem air_sbRelaxed_copy6 : copyAlloc air_sbRelaxed 6 6 = false := copyAlloc_flat 2 (by decide +kernel)
theorem air_sbRelaxed_reg8 : regAlloc air_sbRelaxed 8 6 = false := regAlloc_flat 2 (by decide +kernel)
theorem air_sbRelaxed_copy8 : copyAlloc air_sbRelaxed 8 6 = false := copyAlloc_flat 2 (by decide +kernel)
theorem air_sbRelaxed_reg10 : regAlloc air_sbRelaxed 10 7 = false := regAlloc_flat 2 (by decide +kernel)
theorem air_sbRelaxed_copy10 : copyAlloc air_sbRelaxed 10 7 = false := copyAlloc_flat 2 (by decide +kernel)
theorem air_sbRelaxed_reg17 : regAlloc air_sbRelaxed 17 7 = false := regAlloc_flat 2 (by decide +kernel)
theorem air_sbRelaxed_copy17 : copyAlloc air_sbRelaxed 17 7 = false := copyAlloc_flat 2 (by decide +kernel)
attribute [local air_sem ↓] air_sbRelaxed_slots air_sbRelaxed_reg0 air_sbRelaxed_copy0 air_sbRelaxed_reg3 air_sbRelaxed_copy3 air_sbRelaxed_reg6 air_sbRelaxed_copy6 air_sbRelaxed_reg8 air_sbRelaxed_copy8 air_sbRelaxed_reg10 air_sbRelaxed_copy10 air_sbRelaxed_reg17 air_sbRelaxed_copy17
attribute [local air_sem] air_sbRelaxed_reg0 air_sbRelaxed_copy0 air_sbRelaxed_reg3 air_sbRelaxed_copy3 air_sbRelaxed_reg6 air_sbRelaxed_copy6 air_sbRelaxed_reg8 air_sbRelaxed_copy8 air_sbRelaxed_reg10 air_sbRelaxed_copy10 air_sbRelaxed_reg17 air_sbRelaxed_copy17

theorem air_stackPush_name : air_stackPush.name = "atomics.stackPush" := rfl
theorem air_stackPush_dialect : air_stackPush.dialect = { version := Air2Lean.ZigVersion.v0_16_0, arch := "aarch64", os := "macos", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["aes", "aggressive_fma", "alternate_sextload_cvt_f32_pattern", "altnzcv", "am", "arith_bcc_fusion", "arith_cbz_fusion", "ccdp", "ccidx", "ccpp", "complxnum", "contextidr_el2", "crc", "disable_latency_sched_heuristic", "dit", "dotprod", "el2vmsa", "el3", "flagm", "fp16fml", "fp_armv8", "fptoint", "fullfp16", "fuse_address", "fuse_aes", "fuse_arith_logic", "fuse_crypto_eor", "fuse_csel", "fuse_literals", "jsconv", "lor", "lse", "lse2", "mpam", "neon", "nv", "pan", "pan_rwv", "pauth", "perfmon", "predres", "ras", "rcpc", "rcpc_immo", "rdm", "sb", "sel2", "sha2", "sha3", "specrestrict", "ssbs", "store_pair_suppress", "tlb_rmi", "tracev8_4", "uaops", "v8_1a", "v8_2a", "v8_3a", "v8_4a", "v8a", "vh", "zcm_fpr64", "zcm_gpr64", "zcz", "zcz_gp"], linkLibc := (some true), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_stackPush_body : air_stackPush.body =
  #[⟨77, 1, (.line 2)⟩,
    ⟨0, 2, .alloc⟩,
    ⟨1, 3, (.fieldPtr (.inst 0) 0)⟩,
    ⟨78, 1, (.line 2)⟩,
    ⟨2, 4, (.call (.func "atomic.Value(u32).init" false none) #[(.int 6 (0 : Int))])⟩,
    ⟨3, 1, (.store (.inst 1) (.inst 2))⟩,
    ⟨4, 7, (.fieldPtr (.inst 0) 1)⟩,
    ⟨5, 8, (.elemPtr (.inst 4) (.int 9 (0 : Int)))⟩,
    ⟨6, 1, (.store (.inst 5) (.int 6 (0 : Int)))⟩,
    ⟨7, 8, (.elemPtr (.inst 4) (.int 9 (1 : Int)))⟩,
    ⟨8, 1, (.store (.inst 7) (.int 6 (0 : Int)))⟩,
    ⟨9, 8, (.elemPtr (.inst 4) (.int 9 (2 : Int)))⟩,
    ⟨10, 1, (.store (.inst 9) (.int 6 (0 : Int)))⟩,
    ⟨79, 1, (.dbg (some "s") (some (.inst 0)))⟩,
    ⟨80, 1, (.line 3)⟩,
    ⟨11, 10, .alloc⟩,
    ⟨12, 11, (.fieldPtr (.inst 11) 0)⟩,
    ⟨13, 1, (.store (.inst 12) (.inst 0))⟩,
    ⟨14, 8, (.fieldPtr (.inst 11) 1)⟩,
    ⟨15, 1, (.store (.inst 14) (.int 6 (1 : Int)))⟩,
    ⟨81, 1, (.dbg (some "c1") (some (.inst 11)))⟩,
    ⟨82, 1, (.line 4)⟩,
    ⟨16, 10, .alloc⟩,
    ⟨17, 11, (.fieldPtr (.inst 16) 0)⟩,
    ⟨18, 1, (.store (.inst 17) (.inst 0))⟩,
    ⟨19, 8, (.fieldPtr (.inst 16) 1)⟩,
    ⟨20, 1, (.store (.inst 19) (.int 6 (2 : Int)))⟩,
    ⟨83, 1, (.dbg (some "c2") (some (.inst 16)))⟩,
    ⟨84, 1, (.line 5)⟩,
    ⟨21, 12, (.aggregateInit #[(.inst 11)])⟩,
    ⟨85, 1, (.line 5)⟩,
    ⟨22, 13, (.call (.func "Thread.spawn__anon_26267c27c875" false (some "atomics.push")) #[(.agg 15 #[(.int 9 (16777216 : Int)), (.optNull 16)]), (.inst 21)])⟩,
    ⟨23, 17, (.try (.inst 22) #[⟨24, 18, (.errCode (.inst 22))⟩,
    ⟨86, 1, (.line 5)⟩,
    ⟨25, 19, (.bitcast false (.inst 24))⟩,
    ⟨26, 0, (.wrapErr (.inst 25))⟩,
    ⟨27, 20, (.ret (.inst 26))⟩])⟩,
    ⟨87, 1, (.dbg (some "h1") (some (.inst 23)))⟩,
    ⟨88, 1, (.line 7)⟩,
    ⟨28, 12, (.aggregateInit #[(.inst 16)])⟩,
    ⟨89, 1, (.line 7)⟩,
    ⟨29, 13, (.call (.func "Thread.spawn__anon_26267c27c875" false (some "atomics.push")) #[(.agg 15 #[(.int 9 (16777216 : Int)), (.optNull 16)]), (.inst 28)])⟩,
    ⟨30, 17, (.try (.inst 29) #[⟨31, 18, (.errCode (.inst 29))⟩,
    ⟨90, 1, (.line 6)⟩,
    ⟨91, 1, (.line 6)⟩,
    ⟨32, 1, (.call (.func "Thread.join" false none) #[(.inst 23)])⟩,
    ⟨92, 1, (.line 7)⟩,
    ⟨33, 19, (.bitcast false (.inst 31))⟩,
    ⟨34, 0, (.wrapErr (.inst 33))⟩,
    ⟨35, 20, (.ret (.inst 34))⟩])⟩,
    ⟨93, 1, (.dbg (some "h2") (some (.inst 30)))⟩,
    ⟨94, 1, (.line 8)⟩,
    ⟨95, 1, (.line 8)⟩,
    ⟨36, 1, (.call (.func "Thread.join" false none) #[(.inst 23)])⟩,
    ⟨96, 1, (.line 9)⟩,
    ⟨97, 1, (.line 9)⟩,
    ⟨37, 1, (.call (.func "Thread.join" false none) #[(.inst 30)])⟩,
    ⟨98, 1, (.line 10)⟩,
    ⟨38, 3, (.fieldPtr (.inst 0) 0)⟩,
    ⟨99, 1, (.line 10)⟩,
    ⟨39, 24, (.bitcast false (.inst 38))⟩,
    ⟨100, 1, (.line 10)⟩,
    ⟨40, 6, (.block #[⟨101, 1, (.dbg (some "self") (some (.inst 39)))⟩,
    ⟨102, 1, (.dbg (some "order") (some (.enumTag 25 (2 : Int))))⟩,
    ⟨103, 1, (.line 2)⟩,
    ⟨41, 28, (.fieldPtr (.inst 39) 0)⟩,
    ⟨42, 6, (.atomicLoad (.inst 41) .acquire)⟩,
    ⟨104, 1, (.line 2)⟩,
    ⟨43, 20, (.br 40 (.inst 42))⟩])⟩,
    ⟨105, 1, (.dbg (some "top") (some (.inst 40)))⟩,
    ⟨106, 1, (.line 11)⟩,
    ⟨44, 6, (.arith .mul .checked (.int 6 (100 : Int)) (.inst 40))⟩,
    ⟨107, 1, (.line 11)⟩,
    ⟨45, 7, (.fieldPtr (.inst 0) 1)⟩,
    ⟨108, 1, (.line 11)⟩,
    ⟨46, 9, (.intCast false (.inst 40))⟩,
    ⟨47, 29, (.cmp .lt (.inst 46) (.int 9 (3 : Int)))⟩,
    ⟨48, 1, (.block #[⟨49, 20, (.condBr (.inst 47) #[⟨50, 20, (.br 48 .void)⟩] #[⟨51, 20, (.call (.func "debug.FullPanic((function 'defaultPanic')).outOfBounds" true none) #[(.inst 46), (.int 9 (3 : Int))])⟩,
    ⟨52, 20, .unreach⟩])⟩])⟩,
    ⟨53, 6, (.ptrElemVal (.inst 45) (.inst 46))⟩,
    ⟨109, 1, (.line 11)⟩,
    ⟨54, 6, (.arith .mul .checked (.int 6 (10 : Int)) (.inst 53))⟩,
    ⟨110, 1, (.line 11)⟩,
    ⟨55, 6, (.arith .add .checked (.inst 44) (.inst 54))⟩,
    ⟨111, 1, (.line 11)⟩,
    ⟨56, 7, (.fieldPtr (.inst 0) 1)⟩,
    ⟨112, 1, (.line 11)⟩,
    ⟨57, 7, (.fieldPtr (.inst 0) 1)⟩,
    ⟨113, 1, (.line 11)⟩,
    ⟨58, 9, (.intCast false (.inst 40))⟩,
    ⟨59, 29, (.cmp .lt (.inst 58) (.int 9 (3 : Int)))⟩,
    ⟨60, 1, (.block #[⟨61, 20, (.condBr (.inst 59) #[⟨62, 20, (.br 60 .void)⟩] #[⟨63, 20, (.call (.func "debug.FullPanic((function 'defaultPanic')).outOfBounds" true none) #[(.inst 58), (.int 9 (3 : Int))])⟩,
    ⟨64, 20, .unreach⟩])⟩])⟩,
    ⟨65, 6, (.ptrElemVal (.inst 57) (.inst 58))⟩,
    ⟨114, 1, (.line 11)⟩,
    ⟨66, 9, (.intCast false (.inst 65))⟩,
    ⟨67, 29, (.cmp .lt (.inst 66) (.int 9 (3 : Int)))⟩,
    ⟨68, 1, (.block #[⟨69, 20, (.condBr (.inst 67) #[⟨70, 20, (.br 68 .void)⟩] #[⟨71, 20, (.call (.func "debug.FullPanic((function 'defaultPanic')).outOfBounds" true none) #[(.inst 66), (.int 9 (3 : Int))])⟩,
    ⟨72, 20, .unreach⟩])⟩])⟩,
    ⟨73, 6, (.ptrElemVal (.inst 56) (.inst 66))⟩,
    ⟨115, 1, (.line 11)⟩,
    ⟨74, 6, (.arith .add .checked (.inst 55) (.inst 73))⟩,
    ⟨116, 1, (.line 11)⟩,
    ⟨75, 0, (.wrapErrPayload (.inst 74))⟩,
    ⟨76, 20, (.ret (.inst 75))⟩] := rfl
theorem air_stackPush_types : air_stackPush.types = #[(.errorUnion 19 6), .void, (.ptr "one" false 31), (.ptr "one" false 4), (.struct "atomic.Value(u32)" "extern" #[("raw", 6)]), (.other "fn (u32) atomic.Value(u32)"), (.int false 32), (.ptr "one" false 32), (.ptr "one" false 6), (.int false 64), (.ptr "one" false 33), (.ptr "one" false 2), (.tuple #[10]), (.errorUnion 18 17), (.other "fn (Thread.SpawnConfig, struct { *atomics.PushCtx }) error{LockedMemoryLimitExceeded,OutOfMemory,SystemResources,ThreadQuotaExceeded,Unexpected}!Thread"), (.struct "Thread.SpawnConfig" "auto" #[("stack_size", 9), ("allocator", 16)]), (.optional 34), .thread, (.errorSet (some #["LockedMemoryLimitExceeded", "OutOfMemory", "SystemResources", "ThreadQuotaExceeded", "Unexpected"])), (.errorSet (some #["LockedMemoryLimitExceeded", "OutOfMemory", "SystemResources", "ThreadQuotaExceeded", "Unexpected"])), .noreturn, (.ptr "one" false 17), (.ptr "one" true 17), (.other "fn (Thread) void"), (.ptr "one" true 4), (.enum "builtin.AtomicOrder" 36 true #[("unordered", (0 : Int)), ("monotonic", (1 : Int)), ("acquire", (2 : Int)), ("release", (3 : Int)), ("acq_rel", (4 : Int)), ("seq_cst", (5 : Int))]), (.ptr "one" false 24), (.ptr "one" true 24), (.ptr "one" true 6), .bool, (.other "fn (usize, usize) noreturn"), (.struct "atomics.Stack" "auto" #[("head", 4), ("next", 32)]), (.array 3 6 false), (.struct "atomics.PushCtx" "auto" #[("s", 2), ("node", 6)]), (.struct "mem.Allocator" "auto" #[("ptr", 37), ("vtable", 38)]), (.struct "Thread.PosixThreadImpl" "auto" #[("handle", 39)]), (.int false 3), (.ptr "one" false 40), (.ptr "one" true 41), (.ptr "one" false 42), (.opaque "anyopaque"), (.struct "mem.Allocator.VTable" "auto" #[("alloc", 43), ("resize", 44), ("remap", 45), ("free", 46)]), (.opaque "c.pthread_t__opaque_1"), (.ptr "one" true 47), (.ptr "one" true 48), (.ptr "one" true 49), (.ptr "one" true 50), (.other "fn (*anyopaque, usize, mem.Alignment, usize) ?[*]u8"), (.other "fn (*anyopaque, []u8, mem.Alignment, usize, usize) bool"), (.other "fn (*anyopaque, []u8, mem.Alignment, usize, usize) ?[*]u8"), (.other "fn (*anyopaque, []u8, mem.Alignment, usize) void")] := rfl
theorem air_stackPush_layouts : air_stackPush.layouts = #[{ size := (some 8), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 16), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 32), align := (some 8), offsets := #[0, 8], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 24), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 2), align := (some 2), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 2), align := (some 2), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 16), align := (some 4), offsets := #[0, 4], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 12), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 16), align := (some 8), offsets := #[0, 8], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 16), align := (some 8), offsets := #[0, 8], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 1), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 1), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 32), align := (some 8), offsets := #[0, 8, 16, 24], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_stackPush_params : air_stackPush.params = #[] := rfl
theorem air_stackPush_abiCalls : air_stackPush.abiCalls = #[] := (rfl)
theorem air_stackPush_ioModel : air_stackPush.ioModel = .std := rfl
attribute [local air_sem] air_stackPush_name air_stackPush_dialect air_stackPush_body air_stackPush_types air_stackPush_layouts air_stackPush_params air_stackPush_abiCalls air_stackPush_ioModel

theorem air_stackPush_typed4 (n : Nat) : Typed air_stackPush (n + 2) 4 struct_atomic'Value!40!u32!41!.enc struct_atomic'Value!40!u32!41!.dec :=
  ((Typed.struct (f := air_stackPush) (n := n + 1) (t := 4) (toFields := (fun v : struct_atomic'Value!40!u32!41! => (v.raw))) (ofFields := (fun t : (BitVec 32) => ({ raw := t } : struct_atomic'Value!40!u32!41!))) (fields := #[("raw", 6)]) rfl rfl (fun _ => rfl) (TypedFields.last (Typed.int (f := air_stackPush) (n := n + 0) (t := 6) (s := false) (w := 32) rfl))) : _)
theorem air_stackPush_stored4 (n : Nat) :
    Stored air_stackPush.noBody (n + 2) 4 struct_atomic'Value!40!u32!41!.enc (inferInstance : Zig.Enc struct_atomic'Value!40!u32!41!) :=
  ((Stored.struct (f := air_stackPush.noBody) (n := n + 1) (t := 4) (toFields := (fun v : struct_atomic'Value!40!u32!41! => (v.raw))) (ofFields := (fun t : (BitVec 32) => ({ raw := t } : struct_atomic'Value!40!u32!41!))) (fields := #[("raw", 6)]) (l := { size := (some 4), align := (some 4), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }) rfl rfl rfl rfl rfl rfl (fun _ => rfl) (StoredFields.last (Stored.int (f := air_stackPush.noBody) (n := n + 0) (t := 6) (s := false) (w := 32) rfl rfl))) : _)
theorem air_stackPush_store4 (p : Zig.Ptr) (al : Nat) (w : Value) (h : Encodes struct_atomic'Value!40!u32!41!.enc struct_atomic'Value!40!u32!41!.dec w) :
    storeEnc air_stackPush (some 4) p al w = Zig.store al p (struct_atomic'Value!40!u32!41!.dec w) :=
  Stored.storeEnc (air_stackPush_stored4 50) (encFor_dict rfl rfl rfl) (air_stackPush_typed4 50) p al h
theorem air_stackPush_storeUndef4 (p : Zig.Ptr) (al : Nat) : storeUndefEnc air_stackPush 4 p al = Zig.storeUndef struct_atomic'Value!40!u32!41! al p :=
  Stored.storeUndefEnc (air_stackPush_stored4 50) (encFor_dict rfl rfl rfl) p al
attribute [local air_sem ↓] air_stackPush_store4 air_stackPush_storeUndef4

theorem air_stackPush_slots : slotsOf air_stackPush = [(0, 16, 4), (11, 16, 8), (16, 16, 8)] := slotsOf_flat 3 (by decide +kernel)
theorem air_stackPush_reg0 : regAlloc air_stackPush 0 2 = false := regAlloc_flat 3 (by decide +kernel)
theorem air_stackPush_copy0 : copyAlloc air_stackPush 0 2 = false := copyAlloc_flat 3 (by decide +kernel)
theorem air_stackPush_reg11 : regAlloc air_stackPush 11 10 = false := regAlloc_flat 3 (by decide +kernel)
theorem air_stackPush_copy11 : copyAlloc air_stackPush 11 10 = false := copyAlloc_flat 3 (by decide +kernel)
theorem air_stackPush_reg16 : regAlloc air_stackPush 16 10 = false := regAlloc_flat 3 (by decide +kernel)
theorem air_stackPush_copy16 : copyAlloc air_stackPush 16 10 = false := copyAlloc_flat 3 (by decide +kernel)
attribute [local air_sem ↓] air_stackPush_slots air_stackPush_reg0 air_stackPush_copy0 air_stackPush_reg11 air_stackPush_copy11 air_stackPush_reg16 air_stackPush_copy16
attribute [local air_sem] air_stackPush_reg0 air_stackPush_copy0 air_stackPush_reg11 air_stackPush_copy11 air_stackPush_reg16 air_stackPush_copy16

theorem air_twoPlusTwoW_name : air_twoPlusTwoW.name = "atomics.twoPlusTwoW" := rfl
theorem air_twoPlusTwoW_dialect : air_twoPlusTwoW.dialect = { version := Air2Lean.ZigVersion.v0_16_0, arch := "aarch64", os := "macos", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["aes", "aggressive_fma", "alternate_sextload_cvt_f32_pattern", "altnzcv", "am", "arith_bcc_fusion", "arith_cbz_fusion", "ccdp", "ccidx", "ccpp", "complxnum", "contextidr_el2", "crc", "disable_latency_sched_heuristic", "dit", "dotprod", "el2vmsa", "el3", "flagm", "fp16fml", "fp_armv8", "fptoint", "fullfp16", "fuse_address", "fuse_aes", "fuse_arith_logic", "fuse_crypto_eor", "fuse_csel", "fuse_literals", "jsconv", "lor", "lse", "lse2", "mpam", "neon", "nv", "pan", "pan_rwv", "pauth", "perfmon", "predres", "ras", "rcpc", "rcpc_immo", "rdm", "sb", "sel2", "sha2", "sha3", "specrestrict", "ssbs", "store_pair_suppress", "tlb_rmi", "tracev8_4", "uaops", "v8_1a", "v8_2a", "v8_3a", "v8_4a", "v8a", "vh", "zcm_fpr64", "zcm_gpr64", "zcz", "zcz_gp"], linkLibc := (some true), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_twoPlusTwoW_body : air_twoPlusTwoW.body =
  #[⟨47, 1, (.line 2)⟩,
    ⟨0, 2, .alloc⟩,
    ⟨48, 1, (.line 2)⟩,
    ⟨1, 3, (.call (.func "atomic.Value(u32).init" false none) #[(.int 5 (0 : Int))])⟩,
    ⟨2, 1, (.store (.inst 0) (.inst 1))⟩,
    ⟨49, 1, (.dbg (some "x") (some (.inst 0)))⟩,
    ⟨50, 1, (.line 3)⟩,
    ⟨3, 2, .alloc⟩,
    ⟨51, 1, (.line 3)⟩,
    ⟨4, 3, (.call (.func "atomic.Value(u32).init" false none) #[(.int 5 (0 : Int))])⟩,
    ⟨5, 1, (.store (.inst 3) (.inst 4))⟩,
    ⟨52, 1, (.dbg (some "y") (some (.inst 3)))⟩,
    ⟨53, 1, (.line 4)⟩,
    ⟨6, 6, .alloc⟩,
    ⟨7, 7, (.fieldPtr (.inst 6) 0)⟩,
    ⟨8, 1, (.store (.inst 7) (.inst 0))⟩,
    ⟨9, 7, (.fieldPtr (.inst 6) 1)⟩,
    ⟨10, 1, (.store (.inst 9) (.inst 3))⟩,
    ⟨54, 1, (.dbg (some "c1") (some (.inst 6)))⟩,
    ⟨55, 1, (.line 5)⟩,
    ⟨11, 6, .alloc⟩,
    ⟨12, 7, (.fieldPtr (.inst 11) 0)⟩,
    ⟨13, 1, (.store (.inst 12) (.inst 3))⟩,
    ⟨14, 7, (.fieldPtr (.inst 11) 1)⟩,
    ⟨15, 1, (.store (.inst 14) (.inst 0))⟩,
    ⟨56, 1, (.dbg (some "c2") (some (.inst 11)))⟩,
    ⟨57, 1, (.line 6)⟩,
    ⟨16, 8, (.aggregateInit #[(.inst 6)])⟩,
    ⟨58, 1, (.line 6)⟩,
    ⟨17, 9, (.call (.func "Thread.spawn__anon_99d3205b4060" false (some "atomics.ww")) #[(.agg 11 #[(.int 12 (16777216 : Int)), (.optNull 13)]), (.inst 16)])⟩,
    ⟨18, 14, (.try (.inst 17) #[⟨19, 15, (.errCode (.inst 17))⟩,
    ⟨59, 1, (.line 6)⟩,
    ⟨20, 16, (.bitcast false (.inst 19))⟩,
    ⟨21, 0, (.wrapErr (.inst 20))⟩,
    ⟨22, 17, (.ret (.inst 21))⟩])⟩,
    ⟨60, 1, (.dbg (some "h1") (some (.inst 18)))⟩,
    ⟨61, 1, (.line 8)⟩,
    ⟨23, 8, (.aggregateInit #[(.inst 11)])⟩,
    ⟨62, 1, (.line 8)⟩,
    ⟨24, 9, (.call (.func "Thread.spawn__anon_99d3205b4060" false (some "atomics.ww")) #[(.agg 11 #[(.int 12 (16777216 : Int)), (.optNull 13)]), (.inst 23)])⟩,
    ⟨25, 14, (.try (.inst 24) #[⟨26, 15, (.errCode (.inst 24))⟩,
    ⟨63, 1, (.line 7)⟩,
    ⟨64, 1, (.line 7)⟩,
    ⟨27, 1, (.call (.func "Thread.join" false none) #[(.inst 18)])⟩,
    ⟨65, 1, (.line 8)⟩,
    ⟨28, 16, (.bitcast false (.inst 26))⟩,
    ⟨29, 0, (.wrapErr (.inst 28))⟩,
    ⟨30, 17, (.ret (.inst 29))⟩])⟩,
    ⟨66, 1, (.dbg (some "h2") (some (.inst 25)))⟩,
    ⟨67, 1, (.line 9)⟩,
    ⟨68, 1, (.line 9)⟩,
    ⟨31, 1, (.call (.func "Thread.join" false none) #[(.inst 18)])⟩,
    ⟨69, 1, (.line 10)⟩,
    ⟨70, 1, (.line 10)⟩,
    ⟨32, 1, (.call (.func "Thread.join" false none) #[(.inst 25)])⟩,
    ⟨71, 1, (.line 11)⟩,
    ⟨33, 21, (.bitcast false (.inst 0))⟩,
    ⟨72, 1, (.line 11)⟩,
    ⟨34, 5, (.block #[⟨73, 1, (.dbg (some "self") (some (.inst 33)))⟩,
    ⟨74, 1, (.dbg (some "order") (some (.enumTag 22 (5 : Int))))⟩,
    ⟨75, 1, (.line 2)⟩,
    ⟨35, 25, (.fieldPtr (.inst 33) 0)⟩,
    ⟨36, 5, (.atomicLoad (.inst 35) .seqCst)⟩,
    ⟨76, 1, (.line 2)⟩,
    ⟨37, 17, (.br 34 (.inst 36))⟩])⟩,
    ⟨77, 1, (.line 11)⟩,
    ⟨38, 5, (.arith .mul .checked (.int 5 (10 : Int)) (.inst 34))⟩,
    ⟨78, 1, (.line 11)⟩,
    ⟨39, 21, (.bitcast false (.inst 3))⟩,
    ⟨79, 1, (.line 11)⟩,
    ⟨40, 5, (.block #[⟨80, 1, (.dbg (some "self") (some (.inst 39)))⟩,
    ⟨81, 1, (.dbg (some "order") (some (.enumTag 22 (5 : Int))))⟩,
    ⟨82, 1, (.line 2)⟩,
    ⟨41, 25, (.fieldPtr (.inst 39) 0)⟩,
    ⟨42, 5, (.atomicLoad (.inst 41) .seqCst)⟩,
    ⟨83, 1, (.line 2)⟩,
    ⟨43, 17, (.br 40 (.inst 42))⟩])⟩,
    ⟨84, 1, (.line 11)⟩,
    ⟨44, 5, (.arith .add .checked (.inst 38) (.inst 40))⟩,
    ⟨85, 1, (.line 11)⟩,
    ⟨45, 0, (.wrapErrPayload (.inst 44))⟩,
    ⟨46, 17, (.ret (.inst 45))⟩] := rfl
theorem air_twoPlusTwoW_types : air_twoPlusTwoW.types = #[(.errorUnion 16 5), .void, (.ptr "one" false 3), (.struct "atomic.Value(u32)" "extern" #[("raw", 5)]), (.other "fn (u32) atomic.Value(u32)"), (.int false 32), (.ptr "one" false 26), (.ptr "one" false 2), (.tuple #[6]), (.errorUnion 15 14), (.other "fn (Thread.SpawnConfig, struct { *atomics.WwCtx }) error{LockedMemoryLimitExceeded,OutOfMemory,SystemResources,ThreadQuotaExceeded,Unexpected}!Thread"), (.struct "Thread.SpawnConfig" "auto" #[("stack_size", 12), ("allocator", 13)]), (.int false 64), (.optional 27), .thread, (.errorSet (some #["LockedMemoryLimitExceeded", "OutOfMemory", "SystemResources", "ThreadQuotaExceeded", "Unexpected"])), (.errorSet (some #["LockedMemoryLimitExceeded", "OutOfMemory", "SystemResources", "ThreadQuotaExceeded", "Unexpected"])), .noreturn, (.ptr "one" false 14), (.ptr "one" true 14), (.other "fn (Thread) void"), (.ptr "one" true 3), (.enum "builtin.AtomicOrder" 29 true #[("unordered", (0 : Int)), ("monotonic", (1 : Int)), ("acquire", (2 : Int)), ("release", (3 : Int)), ("acq_rel", (4 : Int)), ("seq_cst", (5 : Int))]), (.ptr "one" false 21), (.ptr "one" true 21), (.ptr "one" true 5), (.struct "atomics.WwCtx" "auto" #[("a", 2), ("b", 2)]), (.struct "mem.Allocator" "auto" #[("ptr", 30), ("vtable", 31)]), (.struct "Thread.PosixThreadImpl" "auto" #[("handle", 32)]), (.int false 3), (.ptr "one" false 33), (.ptr "one" true 34), (.ptr "one" false 35), (.opaque "anyopaque"), (.struct "mem.Allocator.VTable" "auto" #[("alloc", 36), ("resize", 37), ("remap", 38), ("free", 39)]), (.opaque "c.pthread_t__opaque_1"), (.ptr "one" true 40), (.ptr "one" true 41), (.ptr "one" true 42), (.ptr "one" true 43), (.other "fn (*anyopaque, usize, mem.Alignment, usize) ?[*]u8"), (.other "fn (*anyopaque, []u8, mem.Alignment, usize, usize) bool"), (.other "fn (*anyopaque, []u8, mem.Alignment, usize, usize) ?[*]u8"), (.other "fn (*anyopaque, []u8, mem.Alignment, usize) void")] := rfl
theorem air_twoPlusTwoW_layouts : air_twoPlusTwoW.layouts = #[{ size := (some 8), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 16), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 32), align := (some 8), offsets := #[0, 8], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 24), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 2), align := (some 2), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 2), align := (some 2), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 16), align := (some 8), offsets := #[0, 8], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 16), align := (some 8), offsets := #[0, 8], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 1), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 1), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 32), align := (some 8), offsets := #[0, 8, 16, 24], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_twoPlusTwoW_params : air_twoPlusTwoW.params = #[] := rfl
theorem air_twoPlusTwoW_abiCalls : air_twoPlusTwoW.abiCalls = #[] := (rfl)
theorem air_twoPlusTwoW_ioModel : air_twoPlusTwoW.ioModel = .std := rfl
attribute [local air_sem] air_twoPlusTwoW_name air_twoPlusTwoW_dialect air_twoPlusTwoW_body air_twoPlusTwoW_types air_twoPlusTwoW_layouts air_twoPlusTwoW_params air_twoPlusTwoW_abiCalls air_twoPlusTwoW_ioModel

theorem air_twoPlusTwoW_typed3 (n : Nat) : Typed air_twoPlusTwoW (n + 2) 3 struct_atomic'Value!40!u32!41!.enc struct_atomic'Value!40!u32!41!.dec :=
  ((Typed.struct (f := air_twoPlusTwoW) (n := n + 1) (t := 3) (toFields := (fun v : struct_atomic'Value!40!u32!41! => (v.raw))) (ofFields := (fun t : (BitVec 32) => ({ raw := t } : struct_atomic'Value!40!u32!41!))) (fields := #[("raw", 5)]) rfl rfl (fun _ => rfl) (TypedFields.last (Typed.int (f := air_twoPlusTwoW) (n := n + 0) (t := 5) (s := false) (w := 32) rfl))) : _)
theorem air_twoPlusTwoW_stored3 (n : Nat) :
    Stored air_twoPlusTwoW.noBody (n + 2) 3 struct_atomic'Value!40!u32!41!.enc (inferInstance : Zig.Enc struct_atomic'Value!40!u32!41!) :=
  ((Stored.struct (f := air_twoPlusTwoW.noBody) (n := n + 1) (t := 3) (toFields := (fun v : struct_atomic'Value!40!u32!41! => (v.raw))) (ofFields := (fun t : (BitVec 32) => ({ raw := t } : struct_atomic'Value!40!u32!41!))) (fields := #[("raw", 5)]) (l := { size := (some 4), align := (some 4), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }) rfl rfl rfl rfl rfl rfl (fun _ => rfl) (StoredFields.last (Stored.int (f := air_twoPlusTwoW.noBody) (n := n + 0) (t := 5) (s := false) (w := 32) rfl rfl))) : _)
theorem air_twoPlusTwoW_store3 (p : Zig.Ptr) (al : Nat) (w : Value) (h : Encodes struct_atomic'Value!40!u32!41!.enc struct_atomic'Value!40!u32!41!.dec w) :
    storeEnc air_twoPlusTwoW (some 3) p al w = Zig.store al p (struct_atomic'Value!40!u32!41!.dec w) :=
  Stored.storeEnc (air_twoPlusTwoW_stored3 43) (encFor_dict rfl rfl rfl) (air_twoPlusTwoW_typed3 43) p al h
theorem air_twoPlusTwoW_storeUndef3 (p : Zig.Ptr) (al : Nat) : storeUndefEnc air_twoPlusTwoW 3 p al = Zig.storeUndef struct_atomic'Value!40!u32!41! al p :=
  Stored.storeUndefEnc (air_twoPlusTwoW_stored3 43) (encFor_dict rfl rfl rfl) p al
attribute [local air_sem ↓] air_twoPlusTwoW_store3 air_twoPlusTwoW_storeUndef3

theorem air_twoPlusTwoW_slots : slotsOf air_twoPlusTwoW = [(0, 4, 4), (3, 4, 4), (6, 16, 8), (11, 16, 8)] := slotsOf_flat 2 (by decide +kernel)
theorem air_twoPlusTwoW_reg0 : regAlloc air_twoPlusTwoW 0 2 = false := regAlloc_flat 2 (by decide +kernel)
theorem air_twoPlusTwoW_copy0 : copyAlloc air_twoPlusTwoW 0 2 = false := copyAlloc_flat 2 (by decide +kernel)
theorem air_twoPlusTwoW_reg3 : regAlloc air_twoPlusTwoW 3 2 = false := regAlloc_flat 2 (by decide +kernel)
theorem air_twoPlusTwoW_copy3 : copyAlloc air_twoPlusTwoW 3 2 = false := copyAlloc_flat 2 (by decide +kernel)
theorem air_twoPlusTwoW_reg6 : regAlloc air_twoPlusTwoW 6 6 = false := regAlloc_flat 2 (by decide +kernel)
theorem air_twoPlusTwoW_copy6 : copyAlloc air_twoPlusTwoW 6 6 = false := copyAlloc_flat 2 (by decide +kernel)
theorem air_twoPlusTwoW_reg11 : regAlloc air_twoPlusTwoW 11 6 = false := regAlloc_flat 2 (by decide +kernel)
theorem air_twoPlusTwoW_copy11 : copyAlloc air_twoPlusTwoW 11 6 = false := copyAlloc_flat 2 (by decide +kernel)
attribute [local air_sem ↓] air_twoPlusTwoW_slots air_twoPlusTwoW_reg0 air_twoPlusTwoW_copy0 air_twoPlusTwoW_reg3 air_twoPlusTwoW_copy3 air_twoPlusTwoW_reg6 air_twoPlusTwoW_copy6 air_twoPlusTwoW_reg11 air_twoPlusTwoW_copy11
attribute [local air_sem] air_twoPlusTwoW_reg0 air_twoPlusTwoW_copy0 air_twoPlusTwoW_reg3 air_twoPlusTwoW_copy3 air_twoPlusTwoW_reg6 air_twoPlusTwoW_copy6 air_twoPlusTwoW_reg11 air_twoPlusTwoW_copy11

theorem air_ww_slots : slotsOf air_ww = [] := slotsOf_flat 2 (by decide +kernel)
attribute [local air_sem ↓] air_ww_slots

theorem plain_0 : _root_.Air2Lean.Sem.plain .std ["atomic.Value(u32).init"] = true := by decide +kernel
theorem callee_0 : panicOf? "atomic.Value(u32).init" = none := (plain_at plain_0 0 rfl).1
theorem bound_0 : boundStdFn? "atomic.Value(u32).init" .std = none := (plain_at plain_0 0 rfl).2
theorem callee_1 : panicOf? "Thread.spawn__anon_ae7cf9c7699f" = none := rfl
theorem bound_1 : boundStdFn? "Thread.spawn__anon_ae7cf9c7699f" .std = some (.thread .spawn) := (rfl)
theorem callee_2 : panicOf? "Thread.join" = none := rfl
theorem bound_2 : boundStdFn? "Thread.join" .std = some (.thread .join) := (rfl)
theorem callee_3 : panicOf? "Thread.spawn__anon_4c903273ea32" = none := rfl
theorem bound_3 : boundStdFn? "Thread.spawn__anon_4c903273ea32" .std = some (.thread .spawn) := (rfl)
theorem callee_4 : panicOf? "debug.FullPanic((function 'defaultPanic')).outOfBounds" = some .outOfBounds := rfl
theorem callee_5 : panicOf? "Thread.spawn__anon_f596b82cf015" = none := rfl
theorem bound_5 : boundStdFn? "Thread.spawn__anon_f596b82cf015" .std = some (.thread .spawn) := (rfl)
theorem callee_6 : panicOf? "Thread.spawn__anon_26267c27c875" = none := rfl
theorem bound_6 : boundStdFn? "Thread.spawn__anon_26267c27c875" .std = some (.thread .spawn) := (rfl)
theorem callee_7 : panicOf? "Thread.spawn__anon_99d3205b4060" = none := rfl
theorem bound_7 : boundStdFn? "Thread.spawn__anon_99d3205b4060" .std = some (.thread .spawn) := (rfl)

/-- The certified functions, by fully qualified name. -/
def table : Table := [
  "atomic.Value(u32).init"]

def genArms : List (String × (List Value → Zig.MemM Value)) := [
  ("atomic.Value(u32).init", fun args =>
    StateT.lift ((fun v => (struct_atomic'Value!40!u32!41!.enc v)) <$> Atomics.atomic_Value_u32_init ((args.getD 0 .void).toBV 32)))]

theorem gen_names : (genArms.map (·.1)).Nodup :=
  names_of (names := ["atomic.Value(u32).init"]) rfl (by decide +kernel)

/-- The generated definitions as a call oracle (arguments decoded by type). -/
def gen : Oracle := answer (fun _ _ => StateT.lift stuck) genArms

@[local air_sem] theorem gen_at_0 (args : List Value) : gen "atomic.Value(u32).init" args =
    StateT.lift ((fun v => (struct_atomic'Value!40!u32!41!.enc v)) <$> Atomics.atomic_Value_u32_init ((args.getD 0 .void).toBV 32)) :=
  answer_at gen_names 0 rfl args

set_option maxHeartbeats 400000 in
/-- `atomic.Value(u32).init`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem atomic_Value_u32_init_step (call : Oracle) (p0 : BitVec 32) (m : Zig.Mem) :
    (execFunc program call air_atomic_Value_u32_init [(Value.int false 32 p0)]).run m =
      (fun v => ((struct_atomic'Value!40!u32!41!.enc v), m)) <$> Atomics.atomic_Value_u32_init p0 := by
  conv => rhs; rw [Atomics.atomic_Value_u32_init]
  simp (maxSteps := 2000000) only [air_sem, policy_atomic_Value_u32_init, entry_atomic_Value_u32_init, frame_atomic_Value_u32_init, source_0]

theorem atomic_Value_u32_init_fix (args : List Value)
    (h : argsOk air_atomic_Value_u32_init air_atomic_Value_u32_init.params.toList args = true) :
    execFunc program gen air_atomic_Value_u32_init args = gen "atomic.Value(u32).init" args := by
  replace h : argsOk air_atomic_Value_u32_init [0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOk (.int false 32) v0 = true := h0
  rw [valOk_int h0]
  refine StateT.ext fun m => ?_
  rw [atomic_Value_u32_init_step gen (v0.toBV 32)]
  simp only [air_sem]

/-- The generated program satisfies every certified function's AIR equation. -/
theorem gen_fixpoint : Fixpoint program gen table :=
  ⟨(by intro f args hp ha; rw [lookup_atomic_Value_u32_init] at hp; cases hp; exact atomic_Value_u32_init_fix args ha), trivial⟩

/-- The AIR semantics restricted to the certified names, using the complete original
program's lookup and cost policy, is below the
generated program: every terminating AIR behaviour is the generated definition's. -/
theorem run_le_gen : Lean.Order.PartialOrder.rel (runOn program table) gen :=
  run_le_of_table gen_fixpoint

/-- `atomic.Value(u32).init` makes no certified call: its AIR semantics equals the generated definition. -/
theorem atomic_Value_u32_init_run (p0 : BitVec 32) (m : Zig.Mem) :
    (runOn program table "atomic.Value(u32).init" [(Value.int false 32 p0)]).run m =
      (fun v => ((struct_atomic'Value!40!u32!41!.enc v), m)) <$> Atomics.atomic_Value_u32_init p0 := by
  rw [runOn_of_lookup (by decide) lookup_atomic_Value_u32_init]
  exact atomic_Value_u32_init_step _ p0 m

theorem atomic_Value_u32_init_complete (p0 : BitVec 32) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun v => ((struct_atomic'Value!40!u32!41!.enc v), m)) <$> Atomics.atomic_Value_u32_init p0)
      ((runOn program table "atomic.Value(u32).init" [(Value.int false 32 p0)]).run m) :=
  rel_of_eq (atomic_Value_u32_init_run p0 m).symm

/-- The spawn targets as functions of the program on their captured arguments, and the spawn policy.
A target without a task is no certified function: its child is stuck. -/
instance targets : SpawnTargets Atomics.Tgt := .ofTask .available
  (fun
    | (.mpWriter c0) => some ("atomics.mpWriter", [(Value.ptr c0)])
    | (.mpWriterRelaxed c0) => some ("atomics.mpWriterRelaxed", [(Value.ptr c0)])
    | (.sb c0) => some ("atomics.sb", [(Value.ptr c0)])
    | (.push c0) => some ("atomics.push", [(Value.ptr c0)])
    | (.ww c0) => some ("atomics.ww", [(Value.ptr c0)]))
  (fun
    | "atomics.mpWriter", args => some (.mpWriter ((args.getD 0 .void).toPtr))
    | "atomics.mpWriterRelaxed", args => some (.mpWriterRelaxed ((args.getD 0 .void).toPtr))
    | "atomics.sb", args => some (.sb ((args.getD 0 .void).toPtr))
    | "atomics.push", args => some (.push ((args.getD 0 .void).toPtr))
    | "atomics.ww", args => some (.ww ((args.getD 0 .void).toPtr))
    | _, _ => none)

theorem spawn_policy : SpawnTargets.policy Atomics.Tgt = .available := rfl

theorem target_mpWriter (c0 : Zig.Ptr) :
    SpawnTargets.target? none "atomics.mpWriter" [(Value.ptr c0)] = some ((.mpWriter c0) : Atomics.Tgt) :=
  target_ofTask (by simp only [List.getD_cons_zero, List.getD_cons_succ, air_sem]) rfl rfl

theorem target_mpWriterRelaxed (c0 : Zig.Ptr) :
    SpawnTargets.target? none "atomics.mpWriterRelaxed" [(Value.ptr c0)] = some ((.mpWriterRelaxed c0) : Atomics.Tgt) :=
  target_ofTask (by simp only [List.getD_cons_zero, List.getD_cons_succ, air_sem]) rfl rfl

theorem target_sb (c0 : Zig.Ptr) :
    SpawnTargets.target? none "atomics.sb" [(Value.ptr c0)] = some ((.sb c0) : Atomics.Tgt) :=
  target_ofTask (by simp only [List.getD_cons_zero, List.getD_cons_succ, air_sem]) rfl rfl

theorem target_push (c0 : Zig.Ptr) :
    SpawnTargets.target? none "atomics.push" [(Value.ptr c0)] = some ((.push c0) : Atomics.Tgt) :=
  target_ofTask (by simp only [List.getD_cons_zero, List.getD_cons_succ, air_sem]) rfl rfl

theorem target_ww (c0 : Zig.Ptr) :
    SpawnTargets.target? none "atomics.ww" [(Value.ptr c0)] = some ((.ww c0) : Atomics.Tgt) :=
  target_ofTask (by simp only [List.getD_cons_zero, List.getD_cons_succ, air_sem]) rfl rfl

/-- The program has no open interface (`Sem.Environment`). -/
instance : Environment Atomics.Tgt program := .empty (by decide +kernel)

/-- The certified concurrent functions, by fully qualified name. -/
def concTable : Table := [
  "atomics.mpRelAcq",
  "atomics.mpRelaxed",
  "atomics.mpWriter",
  "atomics.mpWriterRelaxed",
  "atomics.push",
  "atomics.sb",
  "atomics.sbRelaxed",
  "atomics.stackPush",
  "atomics.twoPlusTwoW",
  "atomics.ww"]

def genCArms : List (String × (List Value → Zig.ConcM Atomics.Tgt Value)) := [
  ("atomics.mpRelAcq", fun _ =>
    (fun v => (Value.ofExcept (fun x => (Value.int false 32 x)) v)) <$> Atomics.mpRelAcq ),
  ("atomics.mpRelaxed", fun _ =>
    (fun v => (Value.ofExcept (fun x => (Value.int false 32 x)) v)) <$> Atomics.mpRelaxed ),
  ("atomics.mpWriter", fun args =>
    (fun _ => Value.void) <$> Atomics.mpWriter ((args.getD 0 .void).toPtr)),
  ("atomics.mpWriterRelaxed", fun args =>
    (fun _ => Value.void) <$> Atomics.mpWriterRelaxed ((args.getD 0 .void).toPtr)),
  ("atomics.push", fun args =>
    (fun _ => Value.void) <$> Atomics.push ((args.getD 0 .void).toPtr)),
  ("atomics.sb", fun args =>
    (fun _ => Value.void) <$> Atomics.sb ((args.getD 0 .void).toPtr)),
  ("atomics.sbRelaxed", fun _ =>
    (fun v => (Value.ofExcept (fun x => (Value.int false 32 x)) v)) <$> Atomics.sbRelaxed ),
  ("atomics.stackPush", fun _ =>
    (fun v => (Value.ofExcept (fun x => (Value.int false 32 x)) v)) <$> Atomics.stackPush ),
  ("atomics.twoPlusTwoW", fun _ =>
    (fun v => (Value.ofExcept (fun x => (Value.int false 32 x)) v)) <$> Atomics.twoPlusTwoW ),
  ("atomics.ww", fun args =>
    (fun _ => Value.void) <$> Atomics.ww ((args.getD 0 .void).toPtr)),
  ("atomic.Value(u32).init", fun args =>
    Zig.ConcM.liftMem (gen "atomic.Value(u32).init" args))]

theorem genC_names : (genCArms.map (·.1)).Nodup :=
  names_of (names := ["atomics.mpRelAcq", "atomics.mpRelaxed", "atomics.mpWriter", "atomics.mpWriterRelaxed", "atomics.push", "atomics.sb", "atomics.sbRelaxed", "atomics.stackPush", "atomics.twoPlusTwoW", "atomics.ww", "atomic.Value(u32).init"]) rfl (by decide +kernel)

/-- The generated definitions as a call oracle of the concurrent functions; a function without a
sync op runs with no stop. -/
def genC : Oracle (Zig.ConcM Atomics.Tgt) := answer (fun name args => Zig.ConcM.liftMem (gen name args)) genCArms

@[local air_sem] theorem genC_at_0 (args : List Value) : genC "atomics.mpRelAcq" args =
    (fun v => (Value.ofExcept (fun x => (Value.int false 32 x)) v)) <$> Atomics.mpRelAcq  :=
  answer_at genC_names 0 rfl args
@[local air_sem] theorem genC_at_1 (args : List Value) : genC "atomics.mpRelaxed" args =
    (fun v => (Value.ofExcept (fun x => (Value.int false 32 x)) v)) <$> Atomics.mpRelaxed  :=
  answer_at genC_names 1 rfl args
@[local air_sem] theorem genC_at_2 (args : List Value) : genC "atomics.mpWriter" args =
    (fun _ => Value.void) <$> Atomics.mpWriter ((args.getD 0 .void).toPtr) :=
  answer_at genC_names 2 rfl args
@[local air_sem] theorem genC_at_3 (args : List Value) : genC "atomics.mpWriterRelaxed" args =
    (fun _ => Value.void) <$> Atomics.mpWriterRelaxed ((args.getD 0 .void).toPtr) :=
  answer_at genC_names 3 rfl args
@[local air_sem] theorem genC_at_4 (args : List Value) : genC "atomics.push" args =
    (fun _ => Value.void) <$> Atomics.push ((args.getD 0 .void).toPtr) :=
  answer_at genC_names 4 rfl args
@[local air_sem] theorem genC_at_5 (args : List Value) : genC "atomics.sb" args =
    (fun _ => Value.void) <$> Atomics.sb ((args.getD 0 .void).toPtr) :=
  answer_at genC_names 5 rfl args
@[local air_sem] theorem genC_at_6 (args : List Value) : genC "atomics.sbRelaxed" args =
    (fun v => (Value.ofExcept (fun x => (Value.int false 32 x)) v)) <$> Atomics.sbRelaxed  :=
  answer_at genC_names 6 rfl args
@[local air_sem] theorem genC_at_7 (args : List Value) : genC "atomics.stackPush" args =
    (fun v => (Value.ofExcept (fun x => (Value.int false 32 x)) v)) <$> Atomics.stackPush  :=
  answer_at genC_names 7 rfl args
@[local air_sem] theorem genC_at_8 (args : List Value) : genC "atomics.twoPlusTwoW" args =
    (fun v => (Value.ofExcept (fun x => (Value.int false 32 x)) v)) <$> Atomics.twoPlusTwoW  :=
  answer_at genC_names 8 rfl args
@[local air_sem] theorem genC_at_9 (args : List Value) : genC "atomics.ww" args =
    (fun _ => Value.void) <$> Atomics.ww ((args.getD 0 .void).toPtr) :=
  answer_at genC_names 9 rfl args
@[local air_sem] theorem genC_at_10 (args : List Value) : genC "atomic.Value(u32).init" args =
    Zig.ConcM.liftMem (gen "atomic.Value(u32).init" args) :=
  answer_at genC_names 10 rfl args

theorem air_mpRelAcq_atomic0 : atomicFor? air_mpRelAcq .load 3 = some (.int false 32 32) := rfl
theorem air_mpRelAcq_init1 : (initCount? air_mpRelAcq 10 == some (Array.size (α := _root_.Air2Lean.Val) #[(.inst 5)])) = true := rfl
theorem air_mpRelAcq_sentinel10 : sentinelValue? air_mpRelAcq 10 = none := rfl

set_option maxHeartbeats 3600000 in
/-- `atomics.mpRelAcq`: the tree of the AIR semantics, with the generated program answering its calls, equals the generated definition's. -/
theorem mpRelAcq_step  :
    execFunc program genC air_mpRelAcq [] =
      (fun v => (Value.ofExcept (fun x => (Value.int false 32 x)) v)) <$> Atomics.mpRelAcq  := by
  conv => rhs; rw [Atomics.mpRelAcq]
  simp (implicitDefEqProofs := false) (maxSteps := 2000000) only [air_mpRelAcq_name, air_mpRelAcq_dialect, air_mpRelAcq_body, air_mpRelAcq_types, air_mpRelAcq_layouts, air_mpRelAcq_params, air_mpRelAcq_abiCalls, air_mpRelAcq_ioModel, air_sem, policy_mpRelAcq, entry_mpRelAcq, frame_mpRelAcq, air_mpRelAcq_atomic0, air_mpRelAcq_init1, air_mpRelAcq_sentinel10, spawn_policy, Option.toList_none, Value.items?_ofList, target_mpWriter, source_1, callee_0, bound_0, callee_1, bound_1, callee_2, bound_2]
  all_goals repeat (first
    | with_reducible rfl
    | (refine bind_congr (Prod.forall.2 fun _ _ => ?_); try dsimp only)
    | (refine bind_congr fun _ => ?_)
    | (refine ite_congr rfl (fun _ => ?_) fun _ => ?_)
    | (split <;> simp (config := { failIfUnchanged := false }) (implicitDefEqProofs := false) (maxSteps := 2000000) only [air_mpRelAcq_name, air_mpRelAcq_dialect, air_mpRelAcq_body, air_mpRelAcq_types, air_mpRelAcq_layouts, air_mpRelAcq_params, air_mpRelAcq_abiCalls, air_mpRelAcq_ioModel, air_sem, policy_mpRelAcq, entry_mpRelAcq, frame_mpRelAcq, air_mpRelAcq_atomic0, air_mpRelAcq_init1, air_mpRelAcq_sentinel10, spawn_policy, Option.toList_none, Value.items?_ofList, target_mpWriter, source_1, callee_0, bound_0, callee_1, bound_1, callee_2, bound_2])
    | rfl)

theorem mpRelAcq_fix (args : List Value)
    (h : argsOk air_mpRelAcq air_mpRelAcq.params.toList args = true) :
    execFunc program genC air_mpRelAcq args = genC "atomics.mpRelAcq" args := by
  replace h : argsOk air_mpRelAcq [] args = true := h
  obtain rfl := argsOk_nil h
  rw [mpRelAcq_step ]
  simp only [air_sem]

theorem air_mpRelaxed_atomic0 : atomicFor? air_mpRelaxed .load 3 = some (.int false 32 32) := rfl
theorem air_mpRelaxed_init1 : (initCount? air_mpRelaxed 10 == some (Array.size (α := _root_.Air2Lean.Val) #[(.inst 5)])) = true := rfl
theorem air_mpRelaxed_sentinel10 : sentinelValue? air_mpRelaxed 10 = none := rfl

set_option maxHeartbeats 3600000 in
/-- `atomics.mpRelaxed`: the tree of the AIR semantics, with the generated program answering its calls, equals the generated definition's. -/
theorem mpRelaxed_step  :
    execFunc program genC air_mpRelaxed [] =
      (fun v => (Value.ofExcept (fun x => (Value.int false 32 x)) v)) <$> Atomics.mpRelaxed  := by
  conv => rhs; rw [Atomics.mpRelaxed]
  simp (implicitDefEqProofs := false) (maxSteps := 2000000) only [air_mpRelaxed_name, air_mpRelaxed_dialect, air_mpRelaxed_body, air_mpRelaxed_types, air_mpRelaxed_layouts, air_mpRelaxed_params, air_mpRelaxed_abiCalls, air_mpRelaxed_ioModel, air_sem, policy_mpRelaxed, entry_mpRelaxed, frame_mpRelaxed, air_mpRelaxed_atomic0, air_mpRelaxed_init1, air_mpRelaxed_sentinel10, spawn_policy, Option.toList_none, Value.items?_ofList, target_mpWriterRelaxed, source_2, callee_0, bound_0, callee_2, bound_2, callee_3, bound_3]
  all_goals repeat (first
    | with_reducible rfl
    | (refine bind_congr (Prod.forall.2 fun _ _ => ?_); try dsimp only)
    | (refine bind_congr fun _ => ?_)
    | (refine ite_congr rfl (fun _ => ?_) fun _ => ?_)
    | (split <;> simp (config := { failIfUnchanged := false }) (implicitDefEqProofs := false) (maxSteps := 2000000) only [air_mpRelaxed_name, air_mpRelaxed_dialect, air_mpRelaxed_body, air_mpRelaxed_types, air_mpRelaxed_layouts, air_mpRelaxed_params, air_mpRelaxed_abiCalls, air_mpRelaxed_ioModel, air_sem, policy_mpRelaxed, entry_mpRelaxed, frame_mpRelaxed, air_mpRelaxed_atomic0, air_mpRelaxed_init1, air_mpRelaxed_sentinel10, spawn_policy, Option.toList_none, Value.items?_ofList, target_mpWriterRelaxed, source_2, callee_0, bound_0, callee_2, bound_2, callee_3, bound_3])
    | rfl)

theorem mpRelaxed_fix (args : List Value)
    (h : argsOk air_mpRelaxed air_mpRelaxed.params.toList args = true) :
    execFunc program genC air_mpRelaxed args = genC "atomics.mpRelaxed" args := by
  replace h : argsOk air_mpRelaxed [] args = true := h
  obtain rfl := argsOk_nil h
  rw [mpRelaxed_step ]
  simp only [air_sem]

theorem air_mpWriter_atomic0 : atomicFor? air_mpWriter .store 6 = some (.int false 32 32) := rfl
theorem air_mpWriter_name : air_mpWriter.name = "atomics.mpWriter" := rfl
theorem air_mpWriter_dialect : air_mpWriter.dialect = { version := Air2Lean.ZigVersion.v0_16_0, arch := "aarch64", os := "macos", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["aes", "aggressive_fma", "alternate_sextload_cvt_f32_pattern", "altnzcv", "am", "arith_bcc_fusion", "arith_cbz_fusion", "ccdp", "ccidx", "ccpp", "complxnum", "contextidr_el2", "crc", "disable_latency_sched_heuristic", "dit", "dotprod", "el2vmsa", "el3", "flagm", "fp16fml", "fp_armv8", "fptoint", "fullfp16", "fuse_address", "fuse_aes", "fuse_arith_logic", "fuse_crypto_eor", "fuse_csel", "fuse_literals", "jsconv", "lor", "lse", "lse2", "mpam", "neon", "nv", "pan", "pan_rwv", "pauth", "perfmon", "predres", "ras", "rcpc", "rcpc_immo", "rdm", "sb", "sel2", "sha2", "sha3", "specrestrict", "ssbs", "store_pair_suppress", "tlb_rmi", "tracev8_4", "uaops", "v8_1a", "v8_2a", "v8_3a", "v8_4a", "v8a", "vh", "zcm_fpr64", "zcm_gpr64", "zcz", "zcz_gp"], linkLibc := (some true), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_mpWriter_body : air_mpWriter.body =
  #[⟨0, 0, (.arg 0)⟩,
    ⟨11, 1, (.line 2)⟩,
    ⟨1, 4, (.fieldPtr (.inst 0) 0)⟩,
    ⟨2, 5, (.load (.inst 1))⟩,
    ⟨3, 1, (.store (.inst 2) (.int 6 (42 : Int)))⟩,
    ⟨12, 1, (.line 3)⟩,
    ⟨4, 7, (.fieldPtr (.inst 0) 1)⟩,
    ⟨13, 1, (.line 3)⟩,
    ⟨5, 8, (.load (.inst 4))⟩,
    ⟨14, 1, (.line 3)⟩,
    ⟨6, 1, (.block #[⟨15, 1, (.dbg (some "self") (some (.inst 5)))⟩,
    ⟨16, 1, (.dbg (some "value") (some (.int 6 (1 : Int))))⟩,
    ⟨17, 1, (.dbg (some "order") (some (.enumTag 9 (3 : Int))))⟩,
    ⟨18, 1, (.line 2)⟩,
    ⟨7, 5, (.fieldPtr (.inst 5) 0)⟩,
    ⟨8, 1, (.atomicStore (.inst 7) (.int 6 (1 : Int)) .release)⟩,
    ⟨9, 11, (.br 6 .void)⟩])⟩,
    ⟨10, 11, (.ret .void)⟩] := rfl
theorem air_mpWriter_types : air_mpWriter.types = #[(.ptr "one" false 12), .void, (.ptr "one" false 0), (.ptr "one" true 0), (.ptr "one" false 5), (.ptr "one" false 6), (.int false 32), (.ptr "one" false 8), (.ptr "one" false 13), (.enum "builtin.AtomicOrder" 14 true #[("unordered", (0 : Int)), ("monotonic", (1 : Int)), ("acquire", (2 : Int)), ("release", (3 : Int)), ("acq_rel", (4 : Int)), ("seq_cst", (5 : Int))]), (.ptr "one" true 8), .noreturn, (.struct "atomics.MpCtx" "auto" #[("data", 5), ("flag", 8)]), (.struct "atomic.Value(u32)" "extern" #[("raw", 6)]), (.int false 3)] := rfl
theorem air_mpWriter_layouts : air_mpWriter.layouts = #[{ size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 16), align := (some 8), offsets := #[0, 8], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_mpWriter_params : air_mpWriter.params = #[0] := rfl
theorem air_mpWriter_abiCalls : air_mpWriter.abiCalls = #[] := (rfl)
theorem air_mpWriter_ioModel : air_mpWriter.ioModel = .std := rfl

set_option maxHeartbeats 1000000 in
/-- `atomics.mpWriter`: the tree of the AIR semantics (under any call oracle) equals the generated definition's. -/
theorem mpWriter_step (call : Oracle (Zig.ConcM Atomics.Tgt)) (p0 : Zig.Ptr) :
    execFunc program call air_mpWriter [(Value.ptr p0)] =
      (fun _ => Value.void) <$> Atomics.mpWriter p0 := by
  conv => rhs; rw [Atomics.mpWriter]
  simp (implicitDefEqProofs := false) (maxSteps := 2000000) only [air_mpWriter_name, air_mpWriter_dialect, air_mpWriter_body, air_mpWriter_types, air_mpWriter_layouts, air_mpWriter_params, air_mpWriter_abiCalls, air_mpWriter_ioModel, air_sem, policy_mpWriter, entry_mpWriter, frame_mpWriter, air_mpWriter_atomic0, source_3]

theorem mpWriter_fix (args : List Value)
    (h : argsOk air_mpWriter air_mpWriter.params.toList args = true) :
    execFunc program genC air_mpWriter args = genC "atomics.mpWriter" args := by
  replace h : argsOk air_mpWriter [0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOk (.ptr "one" false 12) v0 = true := h0
  rw [valOk_ptr (hs := by decide) h0]
  rw [mpWriter_step genC v0.toPtr]
  simp only [air_sem]

theorem air_mpWriterRelaxed_atomic0 : atomicFor? air_mpWriterRelaxed .store 6 = some (.int false 32 32) := rfl
theorem air_mpWriterRelaxed_name : air_mpWriterRelaxed.name = "atomics.mpWriterRelaxed" := rfl
theorem air_mpWriterRelaxed_dialect : air_mpWriterRelaxed.dialect = { version := Air2Lean.ZigVersion.v0_16_0, arch := "aarch64", os := "macos", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["aes", "aggressive_fma", "alternate_sextload_cvt_f32_pattern", "altnzcv", "am", "arith_bcc_fusion", "arith_cbz_fusion", "ccdp", "ccidx", "ccpp", "complxnum", "contextidr_el2", "crc", "disable_latency_sched_heuristic", "dit", "dotprod", "el2vmsa", "el3", "flagm", "fp16fml", "fp_armv8", "fptoint", "fullfp16", "fuse_address", "fuse_aes", "fuse_arith_logic", "fuse_crypto_eor", "fuse_csel", "fuse_literals", "jsconv", "lor", "lse", "lse2", "mpam", "neon", "nv", "pan", "pan_rwv", "pauth", "perfmon", "predres", "ras", "rcpc", "rcpc_immo", "rdm", "sb", "sel2", "sha2", "sha3", "specrestrict", "ssbs", "store_pair_suppress", "tlb_rmi", "tracev8_4", "uaops", "v8_1a", "v8_2a", "v8_3a", "v8_4a", "v8a", "vh", "zcm_fpr64", "zcm_gpr64", "zcz", "zcz_gp"], linkLibc := (some true), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_mpWriterRelaxed_body : air_mpWriterRelaxed.body =
  #[⟨0, 0, (.arg 0)⟩,
    ⟨11, 1, (.line 2)⟩,
    ⟨1, 4, (.fieldPtr (.inst 0) 0)⟩,
    ⟨2, 5, (.load (.inst 1))⟩,
    ⟨3, 1, (.store (.inst 2) (.int 6 (42 : Int)))⟩,
    ⟨12, 1, (.line 3)⟩,
    ⟨4, 7, (.fieldPtr (.inst 0) 1)⟩,
    ⟨13, 1, (.line 3)⟩,
    ⟨5, 8, (.load (.inst 4))⟩,
    ⟨14, 1, (.line 3)⟩,
    ⟨6, 1, (.block #[⟨15, 1, (.dbg (some "self") (some (.inst 5)))⟩,
    ⟨16, 1, (.dbg (some "value") (some (.int 6 (1 : Int))))⟩,
    ⟨17, 1, (.dbg (some "order") (some (.enumTag 9 (1 : Int))))⟩,
    ⟨18, 1, (.line 2)⟩,
    ⟨7, 5, (.fieldPtr (.inst 5) 0)⟩,
    ⟨8, 1, (.atomicStore (.inst 7) (.int 6 (1 : Int)) .monotonic)⟩,
    ⟨9, 11, (.br 6 .void)⟩])⟩,
    ⟨10, 11, (.ret .void)⟩] := rfl
theorem air_mpWriterRelaxed_types : air_mpWriterRelaxed.types = #[(.ptr "one" false 12), .void, (.ptr "one" false 0), (.ptr "one" true 0), (.ptr "one" false 5), (.ptr "one" false 6), (.int false 32), (.ptr "one" false 8), (.ptr "one" false 13), (.enum "builtin.AtomicOrder" 14 true #[("unordered", (0 : Int)), ("monotonic", (1 : Int)), ("acquire", (2 : Int)), ("release", (3 : Int)), ("acq_rel", (4 : Int)), ("seq_cst", (5 : Int))]), (.ptr "one" true 8), .noreturn, (.struct "atomics.MpCtx" "auto" #[("data", 5), ("flag", 8)]), (.struct "atomic.Value(u32)" "extern" #[("raw", 6)]), (.int false 3)] := rfl
theorem air_mpWriterRelaxed_layouts : air_mpWriterRelaxed.layouts = #[{ size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 16), align := (some 8), offsets := #[0, 8], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_mpWriterRelaxed_params : air_mpWriterRelaxed.params = #[0] := rfl
theorem air_mpWriterRelaxed_abiCalls : air_mpWriterRelaxed.abiCalls = #[] := (rfl)
theorem air_mpWriterRelaxed_ioModel : air_mpWriterRelaxed.ioModel = .std := rfl

set_option maxHeartbeats 1000000 in
/-- `atomics.mpWriterRelaxed`: the tree of the AIR semantics (under any call oracle) equals the generated definition's. -/
theorem mpWriterRelaxed_step (call : Oracle (Zig.ConcM Atomics.Tgt)) (p0 : Zig.Ptr) :
    execFunc program call air_mpWriterRelaxed [(Value.ptr p0)] =
      (fun _ => Value.void) <$> Atomics.mpWriterRelaxed p0 := by
  conv => rhs; rw [Atomics.mpWriterRelaxed]
  simp (implicitDefEqProofs := false) (maxSteps := 2000000) only [air_mpWriterRelaxed_name, air_mpWriterRelaxed_dialect, air_mpWriterRelaxed_body, air_mpWriterRelaxed_types, air_mpWriterRelaxed_layouts, air_mpWriterRelaxed_params, air_mpWriterRelaxed_abiCalls, air_mpWriterRelaxed_ioModel, air_sem, policy_mpWriterRelaxed, entry_mpWriterRelaxed, frame_mpWriterRelaxed, air_mpWriterRelaxed_atomic0, source_4]

theorem mpWriterRelaxed_fix (args : List Value)
    (h : argsOk air_mpWriterRelaxed air_mpWriterRelaxed.params.toList args = true) :
    execFunc program genC air_mpWriterRelaxed args = genC "atomics.mpWriterRelaxed" args := by
  replace h : argsOk air_mpWriterRelaxed [0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOk (.ptr "one" false 12) v0 = true := h0
  rw [valOk_ptr (hs := by decide) h0]
  rw [mpWriterRelaxed_step genC v0.toPtr]
  simp only [air_sem]

theorem air_push_atomic0 : atomicFor? air_push .load 9 = some (.int false 32 32) := rfl
theorem air_push_atomic1 : atomicFor? air_push .cmpxchg 9 = some (.int false 32 32) := rfl

/-- The generated exits of `atomics.push` as AIR exits. -/
def enc_push : Atomics.pushExit → Exit
  | .ret => .ret .void
  | .br6 v => .br 6 (Value.int false 32 v)
  | .br20 => .br 20 .void
  | .br35 v => .br 35 (Value.ofOpt (fun x => (Value.int false 32 x)) v)
  | .br28 v => .br 28 (Value.int false 32 v)
  | .br11 => .br 11 .void
  | .rep12 => .rep 12

set_option maxHeartbeats 3200000 in
theorem push_loop12_body (call : Oracle (Zig.ConcM Atomics.Tgt)) (args : List Value) (slots : List (InstId × Zig.Ptr)) (env : Env) (st : Frame) (x0 : Zig.Ptr)
    (s : Atomics.pushLocals) (h0 : env 0 = some (0, (Value.ptr x0))) (h1 : env 1 = some (4, (.cell 1 4 []))) :
    (execIteration ⟨program, air_push, args, call, (fun _ => none), slots⟩ (Array.toList #[⟨57, 1, (.line 3)⟩,
    ⟨58, 1, (.line 4)⟩,
    ⟨13, 5, (.fieldPtr (.inst 0) 0)⟩,
    ⟨59, 1, (.line 4)⟩,
    ⟨14, 6, (.load (.inst 13))⟩,
    ⟨15, 15, (.fieldPtr (.inst 14) 1)⟩,
    ⟨60, 1, (.line 4)⟩,
    ⟨16, 4, (.fieldPtr (.inst 0) 1)⟩,
    ⟨17, 9, (.load (.inst 16))⟩,
    ⟨61, 1, (.line 4)⟩,
    ⟨18, 16, (.intCast false (.inst 17))⟩,
    ⟨19, 17, (.cmp .lt (.inst 18) (.int 16 (3 : Int)))⟩,
    ⟨20, 1, (.block #[⟨21, 14, (.condBr (.inst 19) #[⟨22, 14, (.br 20 .void)⟩] #[⟨23, 14, (.call (.func "debug.FullPanic((function 'defaultPanic')).outOfBounds" true none) #[(.inst 18), (.int 16 (3 : Int))])⟩,
    ⟨24, 14, .unreach⟩])⟩])⟩,
    ⟨25, 4, (.elemPtr (.inst 15) (.inst 18))⟩,
    ⟨26, 9, (.load (.inst 1))⟩,
    ⟨27, 1, (.store (.inst 25) (.inst 26))⟩,
    ⟨62, 1, (.line 5)⟩,
    ⟨28, 9, (.block #[⟨63, 1, (.line 5)⟩,
    ⟨29, 5, (.fieldPtr (.inst 0) 0)⟩,
    ⟨64, 1, (.line 5)⟩,
    ⟨30, 6, (.load (.inst 29))⟩,
    ⟨31, 7, (.fieldPtr (.inst 30) 0)⟩,
    ⟨65, 1, (.line 5)⟩,
    ⟨32, 9, (.load (.inst 1))⟩,
    ⟨66, 1, (.line 5)⟩,
    ⟨33, 4, (.fieldPtr (.inst 0) 1)⟩,
    ⟨34, 9, (.load (.inst 33))⟩,
    ⟨67, 1, (.line 5)⟩,
    ⟨35, 19, (.block #[⟨68, 1, (.dbg (some "self") (some (.inst 31)))⟩,
    ⟨69, 1, (.dbg (some "expected_value") (some (.inst 32)))⟩,
    ⟨70, 1, (.dbg (some "new_value") (some (.inst 34)))⟩,
    ⟨71, 1, (.dbg (some "success_order") (some (.enumTag 10 (3 : Int))))⟩,
    ⟨72, 1, (.dbg (some "fail_order") (some (.enumTag 10 (1 : Int))))⟩,
    ⟨73, 1, (.line 8)⟩,
    ⟨36, 4, (.fieldPtr (.inst 31) 0)⟩,
    ⟨37, 19, (.cmpxchg true (.inst 36) (.inst 32) (.inst 34) .release .monotonic)⟩,
    ⟨74, 1, (.line 8)⟩,
    ⟨38, 14, (.br 35 (.inst 37))⟩])⟩,
    ⟨39, 17, (.isNonNull (.inst 35))⟩,
    ⟨40, 14, (.condBr (.inst 39) #[⟨41, 9, (.optPayload (.inst 35))⟩,
    ⟨42, 14, (.br 28 (.inst 41))⟩] #[⟨43, 14, (.br 11 .void)⟩])⟩])⟩,
    ⟨44, 1, (.store (.inst 1) (.inst 28))⟩,
    ⟨75, 1, (.line 6)⟩,
    ⟨76, 1, (.dbg none none)⟩,
    ⟨45, 14, (.repeat 12)⟩]) env).run (Frame.setCell st 1 (some (Value.int false 32 s.h))) =
      (fun r => (enc_push r.1, (Frame.setCell st 1 (some (Value.int false 32 r.2.h))))) <$> (Atomics.push.loop12 x0).run s := by
  conv => rhs; rw [Atomics.push.loop12]
  simp (implicitDefEqProofs := false) (maxSteps := 2000000) only [air_push_name, air_push_dialect, air_push_body, air_push_types, air_push_layouts, air_push_params, air_push_abiCalls, air_push_ioModel, air_sem, enc_push, policy_push, entry_push, frame_push, air_push_atomic0, air_push_atomic1, source_5, callee_4, Cert.after_loop, Cert.after_dispatch, mapRes, id_eq, h0, h1, Env.val, Frame.cell]
  all_goals repeat (first
    | with_reducible rfl
    | (refine bind_congr fun _ => ?_)
    | (refine ite_congr rfl (fun _ => ?_) fun _ => ?_)
    | rfl)

theorem push_loop12_comm (call : Oracle (Zig.ConcM Atomics.Tgt)) (args : List Value) (slots : List (InstId × Zig.Ptr)) (env : Env) (st : Frame) (x0 : Zig.Ptr)
    (s : Atomics.pushLocals) (h0 : env 0 = some (0, (Value.ptr x0))) (h1 : env 1 = some (4, (.cell 1 4 []))) :
    (execLoop ⟨program, air_push, args, call, (fun _ => none), slots⟩ 12 #[⟨57, 1, (.line 3)⟩,
    ⟨58, 1, (.line 4)⟩,
    ⟨13, 5, (.fieldPtr (.inst 0) 0)⟩,
    ⟨59, 1, (.line 4)⟩,
    ⟨14, 6, (.load (.inst 13))⟩,
    ⟨15, 15, (.fieldPtr (.inst 14) 1)⟩,
    ⟨60, 1, (.line 4)⟩,
    ⟨16, 4, (.fieldPtr (.inst 0) 1)⟩,
    ⟨17, 9, (.load (.inst 16))⟩,
    ⟨61, 1, (.line 4)⟩,
    ⟨18, 16, (.intCast false (.inst 17))⟩,
    ⟨19, 17, (.cmp .lt (.inst 18) (.int 16 (3 : Int)))⟩,
    ⟨20, 1, (.block #[⟨21, 14, (.condBr (.inst 19) #[⟨22, 14, (.br 20 .void)⟩] #[⟨23, 14, (.call (.func "debug.FullPanic((function 'defaultPanic')).outOfBounds" true none) #[(.inst 18), (.int 16 (3 : Int))])⟩,
    ⟨24, 14, .unreach⟩])⟩])⟩,
    ⟨25, 4, (.elemPtr (.inst 15) (.inst 18))⟩,
    ⟨26, 9, (.load (.inst 1))⟩,
    ⟨27, 1, (.store (.inst 25) (.inst 26))⟩,
    ⟨62, 1, (.line 5)⟩,
    ⟨28, 9, (.block #[⟨63, 1, (.line 5)⟩,
    ⟨29, 5, (.fieldPtr (.inst 0) 0)⟩,
    ⟨64, 1, (.line 5)⟩,
    ⟨30, 6, (.load (.inst 29))⟩,
    ⟨31, 7, (.fieldPtr (.inst 30) 0)⟩,
    ⟨65, 1, (.line 5)⟩,
    ⟨32, 9, (.load (.inst 1))⟩,
    ⟨66, 1, (.line 5)⟩,
    ⟨33, 4, (.fieldPtr (.inst 0) 1)⟩,
    ⟨34, 9, (.load (.inst 33))⟩,
    ⟨67, 1, (.line 5)⟩,
    ⟨35, 19, (.block #[⟨68, 1, (.dbg (some "self") (some (.inst 31)))⟩,
    ⟨69, 1, (.dbg (some "expected_value") (some (.inst 32)))⟩,
    ⟨70, 1, (.dbg (some "new_value") (some (.inst 34)))⟩,
    ⟨71, 1, (.dbg (some "success_order") (some (.enumTag 10 (3 : Int))))⟩,
    ⟨72, 1, (.dbg (some "fail_order") (some (.enumTag 10 (1 : Int))))⟩,
    ⟨73, 1, (.line 8)⟩,
    ⟨36, 4, (.fieldPtr (.inst 31) 0)⟩,
    ⟨37, 19, (.cmpxchg true (.inst 36) (.inst 32) (.inst 34) .release .monotonic)⟩,
    ⟨74, 1, (.line 8)⟩,
    ⟨38, 14, (.br 35 (.inst 37))⟩])⟩,
    ⟨39, 17, (.isNonNull (.inst 35))⟩,
    ⟨40, 14, (.condBr (.inst 39) #[⟨41, 9, (.optPayload (.inst 35))⟩,
    ⟨42, 14, (.br 28 (.inst 41))⟩] #[⟨43, 14, (.br 11 .void)⟩])⟩])⟩,
    ⟨44, 1, (.store (.inst 1) (.inst 28))⟩,
    ⟨75, 1, (.line 6)⟩,
    ⟨76, 1, (.dbg none none)⟩,
    ⟨45, 14, (.repeat 12)⟩] env).run (Frame.setCell st 1 (some (Value.int false 32 s.h))) =
      mapRes enc_push (fun s : Atomics.pushLocals => (Frame.setCell st 1 (some (Value.int false 32 s.h)))) <$> (Zig.loop (Atomics.push.loop12 x0) Atomics.push.again12).run s := by
  unfold execLoop
  exact loop_comm _ _ (Exit.again 12) Atomics.push.again12 enc_push (fun s : Atomics.pushLocals => (Frame.setCell st 1 (some (Value.int false 32 s.h))))
    (fun t => push_loop12_body call args slots env st x0 t h0 h1)
    (by intro e; cases e <;> rfl) s

theorem push_loop12_exits (x0 : Zig.Ptr) (s : Atomics.pushLocals) :
    Returns (fun r => Exit.again 12 (enc_push r.1) = false ∧ exitOk [11] [] (enc_push r.1) = true) ((Zig.loop (Atomics.push.loop12 x0) Atomics.push.again12).run s) := by
  let env : Env := (Env.set (Env.set (fun _ => none) 0 0 (Value.ptr x0)) 1 4 (.cell 1 4 []))
  exact returns_transfer (P := fun e => Exit.again 12 e = false ∧ exitOk [11] [] e = true) (F := fun s : Atomics.pushLocals => (Frame.setCell ({} : Frame) 1 (some (Value.int false 32 s.h))))
    (push_loop12_comm (fun _ _ => Zig.ConcM.liftMem (StateT.lift stuck)) [] [] env {} x0 s (by simp [env, Env.set]) (by simp [env, Env.set]))
    (execLoop_ok _ 12 _ env [11] [] (by simp [wfBody, wfInst, wfCases]))

theorem push_loop12 (call : Oracle (Zig.ConcM Atomics.Tgt)) (args : List Value) (slots : List (InstId × Zig.Ptr)) (env : Env) (st : Frame) (B : Array Inst) (hB : B = #[⟨57, 1, (.line 3)⟩,
    ⟨58, 1, (.line 4)⟩,
    ⟨13, 5, (.fieldPtr (.inst 0) 0)⟩,
    ⟨59, 1, (.line 4)⟩,
    ⟨14, 6, (.load (.inst 13))⟩,
    ⟨15, 15, (.fieldPtr (.inst 14) 1)⟩,
    ⟨60, 1, (.line 4)⟩,
    ⟨16, 4, (.fieldPtr (.inst 0) 1)⟩,
    ⟨17, 9, (.load (.inst 16))⟩,
    ⟨61, 1, (.line 4)⟩,
    ⟨18, 16, (.intCast false (.inst 17))⟩,
    ⟨19, 17, (.cmp .lt (.inst 18) (.int 16 (3 : Int)))⟩,
    ⟨20, 1, (.block #[⟨21, 14, (.condBr (.inst 19) #[⟨22, 14, (.br 20 .void)⟩] #[⟨23, 14, (.call (.func "debug.FullPanic((function 'defaultPanic')).outOfBounds" true none) #[(.inst 18), (.int 16 (3 : Int))])⟩,
    ⟨24, 14, .unreach⟩])⟩])⟩,
    ⟨25, 4, (.elemPtr (.inst 15) (.inst 18))⟩,
    ⟨26, 9, (.load (.inst 1))⟩,
    ⟨27, 1, (.store (.inst 25) (.inst 26))⟩,
    ⟨62, 1, (.line 5)⟩,
    ⟨28, 9, (.block #[⟨63, 1, (.line 5)⟩,
    ⟨29, 5, (.fieldPtr (.inst 0) 0)⟩,
    ⟨64, 1, (.line 5)⟩,
    ⟨30, 6, (.load (.inst 29))⟩,
    ⟨31, 7, (.fieldPtr (.inst 30) 0)⟩,
    ⟨65, 1, (.line 5)⟩,
    ⟨32, 9, (.load (.inst 1))⟩,
    ⟨66, 1, (.line 5)⟩,
    ⟨33, 4, (.fieldPtr (.inst 0) 1)⟩,
    ⟨34, 9, (.load (.inst 33))⟩,
    ⟨67, 1, (.line 5)⟩,
    ⟨35, 19, (.block #[⟨68, 1, (.dbg (some "self") (some (.inst 31)))⟩,
    ⟨69, 1, (.dbg (some "expected_value") (some (.inst 32)))⟩,
    ⟨70, 1, (.dbg (some "new_value") (some (.inst 34)))⟩,
    ⟨71, 1, (.dbg (some "success_order") (some (.enumTag 10 (3 : Int))))⟩,
    ⟨72, 1, (.dbg (some "fail_order") (some (.enumTag 10 (1 : Int))))⟩,
    ⟨73, 1, (.line 8)⟩,
    ⟨36, 4, (.fieldPtr (.inst 31) 0)⟩,
    ⟨37, 19, (.cmpxchg true (.inst 36) (.inst 32) (.inst 34) .release .monotonic)⟩,
    ⟨74, 1, (.line 8)⟩,
    ⟨38, 14, (.br 35 (.inst 37))⟩])⟩,
    ⟨39, 17, (.isNonNull (.inst 35))⟩,
    ⟨40, 14, (.condBr (.inst 39) #[⟨41, 9, (.optPayload (.inst 35))⟩,
    ⟨42, 14, (.br 28 (.inst 41))⟩] #[⟨43, 14, (.br 11 .void)⟩])⟩])⟩,
    ⟨44, 1, (.store (.inst 1) (.inst 28))⟩,
    ⟨75, 1, (.line 6)⟩,
    ⟨76, 1, (.dbg none none)⟩,
    ⟨45, 14, (.repeat 12)⟩])
    (x0 : Zig.Ptr) (s : Atomics.pushLocals)
    (h : env 0 = some (0, (Value.ptr x0)) ∧ env 1 = some (4, (.cell 1 4 [])) ∧ st.cells 1 = some (Value.int false 32 s.h)) :
    (execLoop ⟨program, air_push, args, call, (fun _ => none), slots⟩ 12 B env).run st =
      mapRes enc_push (fun s : Atomics.pushLocals => (Frame.setCell st 1 (some (Value.int false 32 s.h)))) <$>
        (Zig.loop (Atomics.push.loop12 x0) Atomics.push.again12).run s := by
  subst hB
  obtain ⟨h0, h1, hc1⟩ := h
  have e : (Frame.setCell st 1 (some (Value.int false 32 s.h))) = st := by rw [Frame.setCell_eq _ _ _ hc1]
  conv => lhs; rw [← e]
  exact push_loop12_comm call args slots env st x0 s h0 h1

set_option maxHeartbeats 4400000 in
set_option maxRecDepth 1744 in
/-- `atomics.push`: the tree of the AIR semantics (under any call oracle) equals the generated definition's. -/
theorem push_step (call : Oracle (Zig.ConcM Atomics.Tgt)) (p0 : Zig.Ptr) :
    execFunc program call air_push [(Value.ptr p0)] =
      (fun _ => Value.void) <$> Atomics.push p0 := by
  conv => rhs; rw [Atomics.push]
  simp (implicitDefEqProofs := false) (maxSteps := 2000000) only [air_push_name, air_push_dialect, air_push_body, air_push_types, air_push_layouts, air_push_params, air_push_abiCalls, air_push_ioModel, air_sem, enc_push, policy_push, entry_push, frame_push, air_push_atomic0, air_push_atomic1, source_5, callee_4, Cert.after_loop, Cert.after_dispatch, mapRes, id_eq, Env.val, Frame.cell]
  all_goals repeat (first
    | with_reducible rfl
    | ((try with_reducible refine Cert.loop_alone ?_); (first | with_reducible refine Cert.loop_bind (push_loop12 _ _ _ _ _ _ rfl _ _ ?_) (push_loop12_exits _ _) (id_map _) ?_ | with_reducible refine Cert.loop_map (push_loop12 _ _ _ _ _ _ rfl _ _ ?_) (push_loop12_exits _ _) (id_map _) ?_ | with_reducible refine Cert.loop_self (push_loop12 _ _ _ _ _ _ rfl _ _ ?_) (push_loop12_exits _ _) (id_map _) ?_)
       focus (first | exact True.intro | (simp (config := { failIfUnchanged := false }) (implicitDefEqProofs := false) (maxSteps := 2000000) only [air_push_name, air_push_dialect, air_push_body, air_push_types, air_push_layouts, air_push_params, air_push_abiCalls, air_push_ioModel, air_sem, enc_push, policy_push, entry_push, frame_push, air_push_atomic0, air_push_atomic1, source_5, callee_4, Cert.after_loop, Cert.after_dispatch, mapRes, id_eq, Env.val, Frame.cell, Exit.again, exitOk, and_self]; done))
       rintro ⟨e, s⟩ ⟨ha, hk⟩
       cases e <;> simp (config := { failIfUnchanged := false }) (implicitDefEqProofs := false) (maxSteps := 2000000) only [air_push_name, air_push_dialect, air_push_body, air_push_types, air_push_layouts, air_push_params, air_push_abiCalls, air_push_ioModel, air_sem, enc_push, policy_push, entry_push, frame_push, air_push_atomic0, air_push_atomic1, source_5, callee_4, Cert.after_loop, Cert.after_dispatch, mapRes, id_eq, Env.val, Frame.cell, Exit.again, exitOk] at ha hk ⊢)
    | (refine bind_congr fun _ => ?_)
    | (refine ite_congr rfl (fun _ => ?_) fun _ => ?_)
    | rfl)

theorem push_fix (args : List Value)
    (h : argsOk air_push air_push.params.toList args = true) :
    execFunc program genC air_push args = genC "atomics.push" args := by
  replace h : argsOk air_push [0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOk (.ptr "one" false 22) v0 = true := h0
  rw [valOk_ptr (hs := by decide) h0]
  rw [push_step genC v0.toPtr]
  simp only [air_sem]

theorem air_sb_atomic0 : atomicFor? air_sb .store 6 = some (.int false 32 32) := rfl
theorem air_sb_atomic1 : atomicFor? air_sb .load 6 = some (.int false 32 32) := rfl
theorem air_sb_name : air_sb.name = "atomics.sb" := rfl
theorem air_sb_dialect : air_sb.dialect = { version := Air2Lean.ZigVersion.v0_16_0, arch := "aarch64", os := "macos", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["aes", "aggressive_fma", "alternate_sextload_cvt_f32_pattern", "altnzcv", "am", "arith_bcc_fusion", "arith_cbz_fusion", "ccdp", "ccidx", "ccpp", "complxnum", "contextidr_el2", "crc", "disable_latency_sched_heuristic", "dit", "dotprod", "el2vmsa", "el3", "flagm", "fp16fml", "fp_armv8", "fptoint", "fullfp16", "fuse_address", "fuse_aes", "fuse_arith_logic", "fuse_crypto_eor", "fuse_csel", "fuse_literals", "jsconv", "lor", "lse", "lse2", "mpam", "neon", "nv", "pan", "pan_rwv", "pauth", "perfmon", "predres", "ras", "rcpc", "rcpc_immo", "rdm", "sb", "sel2", "sha2", "sha3", "specrestrict", "ssbs", "store_pair_suppress", "tlb_rmi", "tracev8_4", "uaops", "v8_1a", "v8_2a", "v8_3a", "v8_4a", "v8a", "vh", "zcm_fpr64", "zcm_gpr64", "zcz", "zcz_gp"], linkLibc := (some true), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_sb_body : air_sb.body =
  #[⟨0, 0, (.arg 0)⟩,
    ⟨18, 1, (.line 2)⟩,
    ⟨1, 4, (.fieldPtr (.inst 0) 0)⟩,
    ⟨19, 1, (.line 2)⟩,
    ⟨2, 5, (.load (.inst 1))⟩,
    ⟨20, 1, (.line 2)⟩,
    ⟨3, 1, (.block #[⟨21, 1, (.dbg (some "self") (some (.inst 2)))⟩,
    ⟨22, 1, (.dbg (some "value") (some (.int 6 (1 : Int))))⟩,
    ⟨23, 1, (.dbg (some "order") (some (.enumTag 7 (1 : Int))))⟩,
    ⟨24, 1, (.line 2)⟩,
    ⟨4, 9, (.fieldPtr (.inst 2) 0)⟩,
    ⟨5, 1, (.atomicStore (.inst 4) (.int 6 (1 : Int)) .monotonic)⟩,
    ⟨6, 10, (.br 3 .void)⟩])⟩,
    ⟨25, 1, (.line 3)⟩,
    ⟨7, 11, (.fieldPtr (.inst 0) 2)⟩,
    ⟨8, 9, (.load (.inst 7))⟩,
    ⟨26, 1, (.line 3)⟩,
    ⟨9, 4, (.fieldPtr (.inst 0) 1)⟩,
    ⟨27, 1, (.line 3)⟩,
    ⟨10, 5, (.load (.inst 9))⟩,
    ⟨11, 12, (.bitcast false (.inst 10))⟩,
    ⟨28, 1, (.line 3)⟩,
    ⟨12, 6, (.block #[⟨29, 1, (.dbg (some "self") (some (.inst 11)))⟩,
    ⟨30, 1, (.dbg (some "order") (some (.enumTag 7 (1 : Int))))⟩,
    ⟨31, 1, (.line 2)⟩,
    ⟨13, 15, (.fieldPtr (.inst 11) 0)⟩,
    ⟨14, 6, (.atomicLoad (.inst 13) .monotonic)⟩,
    ⟨32, 1, (.line 2)⟩,
    ⟨15, 10, (.br 12 (.inst 14))⟩])⟩,
    ⟨16, 1, (.store (.inst 8) (.inst 12))⟩,
    ⟨17, 10, (.ret .void)⟩] := rfl
theorem air_sb_types : air_sb.types = #[(.ptr "one" false 16), .void, (.ptr "one" false 0), (.ptr "one" true 0), (.ptr "one" false 5), (.ptr "one" false 17), (.int false 32), (.enum "builtin.AtomicOrder" 18 true #[("unordered", (0 : Int)), ("monotonic", (1 : Int)), ("acquire", (2 : Int)), ("release", (3 : Int)), ("acq_rel", (4 : Int)), ("seq_cst", (5 : Int))]), (.ptr "one" true 5), (.ptr "one" false 6), .noreturn, (.ptr "one" false 9), (.ptr "one" true 17), (.ptr "one" false 12), (.ptr "one" true 12), (.ptr "one" true 6), (.struct "atomics.SbCtx" "auto" #[("mine", 5), ("other", 5), ("out", 9)]), (.struct "atomic.Value(u32)" "extern" #[("raw", 6)]), (.int false 3)] := rfl
theorem air_sb_layouts : air_sb.layouts = #[{ size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 24), align := (some 8), offsets := #[0, 8, 16], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_sb_params : air_sb.params = #[0] := rfl
theorem air_sb_abiCalls : air_sb.abiCalls = #[] := (rfl)
theorem air_sb_ioModel : air_sb.ioModel = .std := rfl

set_option maxHeartbeats 1800000 in
/-- `atomics.sb`: the tree of the AIR semantics (under any call oracle) equals the generated definition's. -/
theorem sb_step (call : Oracle (Zig.ConcM Atomics.Tgt)) (p0 : Zig.Ptr) :
    execFunc program call air_sb [(Value.ptr p0)] =
      (fun _ => Value.void) <$> Atomics.sb p0 := by
  conv => rhs; rw [Atomics.sb]
  simp (implicitDefEqProofs := false) (maxSteps := 2000000) only [air_sb_name, air_sb_dialect, air_sb_body, air_sb_types, air_sb_layouts, air_sb_params, air_sb_abiCalls, air_sb_ioModel, air_sem, policy_sb, entry_sb, frame_sb, air_sb_atomic0, air_sb_atomic1, source_6]

theorem sb_fix (args : List Value)
    (h : argsOk air_sb air_sb.params.toList args = true) :
    execFunc program genC air_sb args = genC "atomics.sb" args := by
  replace h : argsOk air_sb [0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOk (.ptr "one" false 16) v0 = true := h0
  rw [valOk_ptr (hs := by decide) h0]
  rw [sb_step genC v0.toPtr]
  simp only [air_sem]

theorem air_sbRelaxed_init0 : (initCount? air_sbRelaxed 10 == some (Array.size (α := _root_.Air2Lean.Val) #[(.inst 10)])) = true := rfl
theorem air_sbRelaxed_init1 : (initCount? air_sbRelaxed 10 == some (Array.size (α := _root_.Air2Lean.Val) #[(.inst 17)])) = true := rfl
theorem air_sbRelaxed_sentinel10 : sentinelValue? air_sbRelaxed 10 = none := rfl

set_option maxHeartbeats 5200000 in
set_option maxRecDepth 1760 in
/-- `atomics.sbRelaxed`: the tree of the AIR semantics, with the generated program answering its calls, equals the generated definition's. -/
theorem sbRelaxed_step  :
    execFunc program genC air_sbRelaxed [] =
      (fun v => (Value.ofExcept (fun x => (Value.int false 32 x)) v)) <$> Atomics.sbRelaxed  := by
  conv => rhs; rw [Atomics.sbRelaxed]
  simp (implicitDefEqProofs := false) (maxSteps := 2000000) only [air_sbRelaxed_name, air_sbRelaxed_dialect, air_sbRelaxed_body, air_sbRelaxed_types, air_sbRelaxed_layouts, air_sbRelaxed_params, air_sbRelaxed_abiCalls, air_sbRelaxed_ioModel, air_sem, policy_sbRelaxed, entry_sbRelaxed, frame_sbRelaxed, air_sbRelaxed_init0, air_sbRelaxed_init1, air_sbRelaxed_sentinel10, spawn_policy, Option.toList_none, Value.items?_ofList, target_sb, source_7, callee_0, bound_0, callee_2, bound_2, callee_5, bound_5]
  all_goals repeat (first
    | with_reducible rfl
    | (refine bind_congr (Prod.forall.2 fun _ _ => ?_); try dsimp only)
    | (refine bind_congr fun _ => ?_)
    | (refine ite_congr rfl (fun _ => ?_) fun _ => ?_)
    | (split <;> simp (config := { failIfUnchanged := false }) (implicitDefEqProofs := false) (maxSteps := 2000000) only [air_sbRelaxed_name, air_sbRelaxed_dialect, air_sbRelaxed_body, air_sbRelaxed_types, air_sbRelaxed_layouts, air_sbRelaxed_params, air_sbRelaxed_abiCalls, air_sbRelaxed_ioModel, air_sem, policy_sbRelaxed, entry_sbRelaxed, frame_sbRelaxed, air_sbRelaxed_init0, air_sbRelaxed_init1, air_sbRelaxed_sentinel10, spawn_policy, Option.toList_none, Value.items?_ofList, target_sb, source_7, callee_0, bound_0, callee_2, bound_2, callee_5, bound_5])
    | rfl)

theorem sbRelaxed_fix (args : List Value)
    (h : argsOk air_sbRelaxed air_sbRelaxed.params.toList args = true) :
    execFunc program genC air_sbRelaxed args = genC "atomics.sbRelaxed" args := by
  replace h : argsOk air_sbRelaxed [] args = true := h
  obtain rfl := argsOk_nil h
  rw [sbRelaxed_step ]
  simp only [air_sem]

theorem air_stackPush_atomic0 : atomicFor? air_stackPush .load 6 = some (.int false 32 32) := rfl
theorem air_stackPush_init1 : (initCount? air_stackPush 12 == some (Array.size (α := _root_.Air2Lean.Val) #[(.inst 11)])) = true := rfl
theorem air_stackPush_init2 : (initCount? air_stackPush 12 == some (Array.size (α := _root_.Air2Lean.Val) #[(.inst 16)])) = true := rfl
theorem air_stackPush_sentinel12 : sentinelValue? air_stackPush 12 = none := rfl

set_option maxHeartbeats 7200000 in
set_option maxRecDepth 2384 in
/-- `atomics.stackPush`: the tree of the AIR semantics, with the generated program answering its calls, equals the generated definition's. -/
theorem stackPush_step  :
    execFunc program genC air_stackPush [] =
      (fun v => (Value.ofExcept (fun x => (Value.int false 32 x)) v)) <$> Atomics.stackPush  := by
  conv => rhs; rw [Atomics.stackPush]
  simp (implicitDefEqProofs := false) (maxSteps := 2000000) only [air_stackPush_name, air_stackPush_dialect, air_stackPush_body, air_stackPush_types, air_stackPush_layouts, air_stackPush_params, air_stackPush_abiCalls, air_stackPush_ioModel, air_sem, policy_stackPush, entry_stackPush, frame_stackPush, air_stackPush_atomic0, air_stackPush_init1, air_stackPush_init2, air_stackPush_sentinel12, spawn_policy, Option.toList_none, Value.items?_ofList, target_push, source_8, callee_0, bound_0, callee_2, bound_2, callee_4, callee_6, bound_6]
  all_goals repeat (first
    | with_reducible rfl
    | (refine bind_congr (Prod.forall.2 fun _ _ => ?_); try dsimp only)
    | (refine bind_congr fun _ => ?_)
    | (refine ite_congr rfl (fun _ => ?_) fun _ => ?_)
    | (split <;> simp (config := { failIfUnchanged := false }) (implicitDefEqProofs := false) (maxSteps := 2000000) only [air_stackPush_name, air_stackPush_dialect, air_stackPush_body, air_stackPush_types, air_stackPush_layouts, air_stackPush_params, air_stackPush_abiCalls, air_stackPush_ioModel, air_sem, policy_stackPush, entry_stackPush, frame_stackPush, air_stackPush_atomic0, air_stackPush_init1, air_stackPush_init2, air_stackPush_sentinel12, spawn_policy, Option.toList_none, Value.items?_ofList, target_push, source_8, callee_0, bound_0, callee_2, bound_2, callee_4, callee_6, bound_6])
    | rfl)

theorem stackPush_fix (args : List Value)
    (h : argsOk air_stackPush air_stackPush.params.toList args = true) :
    execFunc program genC air_stackPush args = genC "atomics.stackPush" args := by
  replace h : argsOk air_stackPush [] args = true := h
  obtain rfl := argsOk_nil h
  rw [stackPush_step ]
  simp only [air_sem]

theorem air_twoPlusTwoW_atomic0 : atomicFor? air_twoPlusTwoW .load 5 = some (.int false 32 32) := rfl
theorem air_twoPlusTwoW_init1 : (initCount? air_twoPlusTwoW 8 == some (Array.size (α := _root_.Air2Lean.Val) #[(.inst 6)])) = true := rfl
theorem air_twoPlusTwoW_init2 : (initCount? air_twoPlusTwoW 8 == some (Array.size (α := _root_.Air2Lean.Val) #[(.inst 11)])) = true := rfl
theorem air_twoPlusTwoW_sentinel8 : sentinelValue? air_twoPlusTwoW 8 = none := rfl

set_option maxHeartbeats 5200000 in
set_option maxRecDepth 1888 in
/-- `atomics.twoPlusTwoW`: the tree of the AIR semantics, with the generated program answering its calls, equals the generated definition's. -/
theorem twoPlusTwoW_step  :
    execFunc program genC air_twoPlusTwoW [] =
      (fun v => (Value.ofExcept (fun x => (Value.int false 32 x)) v)) <$> Atomics.twoPlusTwoW  := by
  conv => rhs; rw [Atomics.twoPlusTwoW]
  simp (implicitDefEqProofs := false) (maxSteps := 2000000) only [air_twoPlusTwoW_name, air_twoPlusTwoW_dialect, air_twoPlusTwoW_body, air_twoPlusTwoW_types, air_twoPlusTwoW_layouts, air_twoPlusTwoW_params, air_twoPlusTwoW_abiCalls, air_twoPlusTwoW_ioModel, air_sem, policy_twoPlusTwoW, entry_twoPlusTwoW, frame_twoPlusTwoW, air_twoPlusTwoW_atomic0, air_twoPlusTwoW_init1, air_twoPlusTwoW_init2, air_twoPlusTwoW_sentinel8, spawn_policy, Option.toList_none, Value.items?_ofList, target_ww, source_9, callee_0, bound_0, callee_2, bound_2, callee_7, bound_7]
  all_goals repeat (first
    | with_reducible rfl
    | (refine bind_congr (Prod.forall.2 fun _ _ => ?_); try dsimp only)
    | (refine bind_congr fun _ => ?_)
    | (refine ite_congr rfl (fun _ => ?_) fun _ => ?_)
    | (split <;> simp (config := { failIfUnchanged := false }) (implicitDefEqProofs := false) (maxSteps := 2000000) only [air_twoPlusTwoW_name, air_twoPlusTwoW_dialect, air_twoPlusTwoW_body, air_twoPlusTwoW_types, air_twoPlusTwoW_layouts, air_twoPlusTwoW_params, air_twoPlusTwoW_abiCalls, air_twoPlusTwoW_ioModel, air_sem, policy_twoPlusTwoW, entry_twoPlusTwoW, frame_twoPlusTwoW, air_twoPlusTwoW_atomic0, air_twoPlusTwoW_init1, air_twoPlusTwoW_init2, air_twoPlusTwoW_sentinel8, spawn_policy, Option.toList_none, Value.items?_ofList, target_ww, source_9, callee_0, bound_0, callee_2, bound_2, callee_7, bound_7])
    | rfl)

theorem twoPlusTwoW_fix (args : List Value)
    (h : argsOk air_twoPlusTwoW air_twoPlusTwoW.params.toList args = true) :
    execFunc program genC air_twoPlusTwoW args = genC "atomics.twoPlusTwoW" args := by
  replace h : argsOk air_twoPlusTwoW [] args = true := h
  obtain rfl := argsOk_nil h
  rw [twoPlusTwoW_step ]
  simp only [air_sem]

theorem air_ww_atomic0 : atomicFor? air_ww .store 6 = some (.int false 32 32) := rfl
theorem air_ww_name : air_ww.name = "atomics.ww" := rfl
theorem air_ww_dialect : air_ww.dialect = { version := Air2Lean.ZigVersion.v0_16_0, arch := "aarch64", os := "macos", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["aes", "aggressive_fma", "alternate_sextload_cvt_f32_pattern", "altnzcv", "am", "arith_bcc_fusion", "arith_cbz_fusion", "ccdp", "ccidx", "ccpp", "complxnum", "contextidr_el2", "crc", "disable_latency_sched_heuristic", "dit", "dotprod", "el2vmsa", "el3", "flagm", "fp16fml", "fp_armv8", "fptoint", "fullfp16", "fuse_address", "fuse_aes", "fuse_arith_logic", "fuse_crypto_eor", "fuse_csel", "fuse_literals", "jsconv", "lor", "lse", "lse2", "mpam", "neon", "nv", "pan", "pan_rwv", "pauth", "perfmon", "predres", "ras", "rcpc", "rcpc_immo", "rdm", "sb", "sel2", "sha2", "sha3", "specrestrict", "ssbs", "store_pair_suppress", "tlb_rmi", "tracev8_4", "uaops", "v8_1a", "v8_2a", "v8_3a", "v8_4a", "v8a", "vh", "zcm_fpr64", "zcm_gpr64", "zcz", "zcz_gp"], linkLibc := (some true), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_ww_body : air_ww.body =
  #[⟨0, 0, (.arg 0)⟩,
    ⟨14, 1, (.line 2)⟩,
    ⟨1, 4, (.fieldPtr (.inst 0) 0)⟩,
    ⟨15, 1, (.line 2)⟩,
    ⟨2, 5, (.load (.inst 1))⟩,
    ⟨16, 1, (.line 2)⟩,
    ⟨3, 1, (.block #[⟨17, 1, (.dbg (some "self") (some (.inst 2)))⟩,
    ⟨18, 1, (.dbg (some "value") (some (.int 6 (1 : Int))))⟩,
    ⟨19, 1, (.dbg (some "order") (some (.enumTag 7 (1 : Int))))⟩,
    ⟨20, 1, (.line 2)⟩,
    ⟨4, 9, (.fieldPtr (.inst 2) 0)⟩,
    ⟨5, 1, (.atomicStore (.inst 4) (.int 6 (1 : Int)) .monotonic)⟩,
    ⟨6, 10, (.br 3 .void)⟩])⟩,
    ⟨21, 1, (.line 3)⟩,
    ⟨7, 4, (.fieldPtr (.inst 0) 1)⟩,
    ⟨22, 1, (.line 3)⟩,
    ⟨8, 5, (.load (.inst 7))⟩,
    ⟨23, 1, (.line 3)⟩,
    ⟨9, 1, (.block #[⟨24, 1, (.dbg (some "self") (some (.inst 8)))⟩,
    ⟨25, 1, (.dbg (some "value") (some (.int 6 (2 : Int))))⟩,
    ⟨26, 1, (.dbg (some "order") (some (.enumTag 7 (1 : Int))))⟩,
    ⟨27, 1, (.line 2)⟩,
    ⟨10, 9, (.fieldPtr (.inst 8) 0)⟩,
    ⟨11, 1, (.atomicStore (.inst 10) (.int 6 (2 : Int)) .monotonic)⟩,
    ⟨12, 10, (.br 9 .void)⟩])⟩,
    ⟨13, 10, (.ret .void)⟩] := rfl
theorem air_ww_types : air_ww.types = #[(.ptr "one" false 11), .void, (.ptr "one" false 0), (.ptr "one" true 0), (.ptr "one" false 5), (.ptr "one" false 12), (.int false 32), (.enum "builtin.AtomicOrder" 13 true #[("unordered", (0 : Int)), ("monotonic", (1 : Int)), ("acquire", (2 : Int)), ("release", (3 : Int)), ("acq_rel", (4 : Int)), ("seq_cst", (5 : Int))]), (.ptr "one" true 5), (.ptr "one" false 6), .noreturn, (.struct "atomics.WwCtx" "auto" #[("a", 5), ("b", 5)]), (.struct "atomic.Value(u32)" "extern" #[("raw", 6)]), (.int false 3)] := rfl
theorem air_ww_layouts : air_ww.layouts = #[{ size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 16), align := (some 8), offsets := #[0, 8], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_ww_params : air_ww.params = #[0] := rfl
theorem air_ww_abiCalls : air_ww.abiCalls = #[] := (rfl)
theorem air_ww_ioModel : air_ww.ioModel = .std := rfl

set_option maxHeartbeats 1600000 in
/-- `atomics.ww`: the tree of the AIR semantics (under any call oracle) equals the generated definition's. -/
theorem ww_step (call : Oracle (Zig.ConcM Atomics.Tgt)) (p0 : Zig.Ptr) :
    execFunc program call air_ww [(Value.ptr p0)] =
      (fun _ => Value.void) <$> Atomics.ww p0 := by
  conv => rhs; rw [Atomics.ww]
  simp (implicitDefEqProofs := false) (maxSteps := 2000000) only [air_ww_name, air_ww_dialect, air_ww_body, air_ww_types, air_ww_layouts, air_ww_params, air_ww_abiCalls, air_ww_ioModel, air_sem, policy_ww, entry_ww, frame_ww, air_ww_atomic0, source_10]

theorem ww_fix (args : List Value)
    (h : argsOk air_ww air_ww.params.toList args = true) :
    execFunc program genC air_ww args = genC "atomics.ww" args := by
  replace h : argsOk air_ww [0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOk (.ptr "one" false 11) v0 = true := h0
  rw [valOk_ptr (hs := by decide) h0]
  rw [ww_step genC v0.toPtr]
  simp only [air_sem]

/-- The generated program satisfies every certified concurrent function's AIR equation. -/
theorem genC_fixpoint : FixpointC program genC concTable :=
  ⟨(by intro f args hp ha; rw [lookup_mpRelAcq] at hp; cases hp; exact mpRelAcq_fix args ha), (by intro f args hp ha; rw [lookup_mpRelaxed] at hp; cases hp; exact mpRelaxed_fix args ha), (by intro f args hp ha; rw [lookup_mpWriter] at hp; cases hp; exact mpWriter_fix args ha), (by intro f args hp ha; rw [lookup_mpWriterRelaxed] at hp; cases hp; exact mpWriterRelaxed_fix args ha), (by intro f args hp ha; rw [lookup_push] at hp; cases hp; exact push_fix args ha), (by intro f args hp ha; rw [lookup_sb] at hp; cases hp; exact sb_fix args ha), (by intro f args hp ha; rw [lookup_sbRelaxed] at hp; cases hp; exact sbRelaxed_fix args ha), (by intro f args hp ha; rw [lookup_stackPush] at hp; cases hp; exact stackPush_fix args ha), (by intro f args hp ha; rw [lookup_twoPlusTwoW] at hp; cases hp; exact twoPlusTwoW_fix args ha), (by intro f args hp ha; rw [lookup_ww] at hp; cases hp; exact ww_fix args ha), trivial⟩

/-- Every tree of the AIR semantics of the certified names is below the generated program's: each
result, panic and stop at a sync op that it has is the generated definition's. -/
theorem runConc_le_gen : Lean.Order.PartialOrder.rel (runConc Atomics.Tgt program table concTable) genC :=
  runConc_le_of_table run_le_gen genC_fixpoint (.of_answers (arms := genCArms)
    ⟨⟨_, lookup_mpRelAcq⟩, ⟨_, lookup_mpRelaxed⟩, ⟨_, lookup_mpWriter⟩, ⟨_, lookup_mpWriterRelaxed⟩, ⟨_, lookup_push⟩, ⟨_, lookup_sb⟩, ⟨_, lookup_sbRelaxed⟩, ⟨_, lookup_stackPush⟩, ⟨_, lookup_twoPlusTwoW⟩, ⟨_, lookup_ww⟩, trivial⟩
    ⟨fun h => absurd (List.mem_of_getElem? (i := 0) rfl) h,
      fun h => absurd (List.mem_of_getElem? (i := 1) rfl) h,
      fun h => absurd (List.mem_of_getElem? (i := 2) rfl) h,
      fun h => absurd (List.mem_of_getElem? (i := 3) rfl) h,
      fun h => absurd (List.mem_of_getElem? (i := 4) rfl) h,
      fun h => absurd (List.mem_of_getElem? (i := 5) rfl) h,
      fun h => absurd (List.mem_of_getElem? (i := 6) rfl) h,
      fun h => absurd (List.mem_of_getElem? (i := 7) rfl) h,
      fun h => absurd (List.mem_of_getElem? (i := 8) rfl) h,
      fun h => absurd (List.mem_of_getElem? (i := 9) rfl) h,
      fun _ _ => others_of_lookup lookup_atomic_Value_u32_init,
      trivial⟩
    fun _ _ => others_of_plain rfl (by decide +kernel))

/-- A thread spawned for `atomics.mpWriter` runs it on the captured arguments: the generated dispatcher runs
the same definition. -/
theorem dispatch_mpWriter (c0 : Zig.Ptr) :
    runTask genC ((.mpWriter c0) : Atomics.Tgt) = Atomics.dispatch (.mpWriter c0) := by
  show (discard (genC "atomics.mpWriter" [(Value.ptr c0)]) : Zig.ConcM Atomics.Tgt Unit) = _
  simp only [Atomics.dispatch, Cert.discard_map, air_sem]

/-- A thread spawned for `atomics.mpWriterRelaxed` runs it on the captured arguments: the generated dispatcher runs
the same definition. -/
theorem dispatch_mpWriterRelaxed (c0 : Zig.Ptr) :
    runTask genC ((.mpWriterRelaxed c0) : Atomics.Tgt) = Atomics.dispatch (.mpWriterRelaxed c0) := by
  show (discard (genC "atomics.mpWriterRelaxed" [(Value.ptr c0)]) : Zig.ConcM Atomics.Tgt Unit) = _
  simp only [Atomics.dispatch, Cert.discard_map, air_sem]

/-- A thread spawned for `atomics.sb` runs it on the captured arguments: the generated dispatcher runs
the same definition. -/
theorem dispatch_sb (c0 : Zig.Ptr) :
    runTask genC ((.sb c0) : Atomics.Tgt) = Atomics.dispatch (.sb c0) := by
  show (discard (genC "atomics.sb" [(Value.ptr c0)]) : Zig.ConcM Atomics.Tgt Unit) = _
  simp only [Atomics.dispatch, Cert.discard_map, air_sem]

/-- A thread spawned for `atomics.push` runs it on the captured arguments: the generated dispatcher runs
the same definition. -/
theorem dispatch_push (c0 : Zig.Ptr) :
    runTask genC ((.push c0) : Atomics.Tgt) = Atomics.dispatch (.push c0) := by
  show (discard (genC "atomics.push" [(Value.ptr c0)]) : Zig.ConcM Atomics.Tgt Unit) = _
  simp only [Atomics.dispatch, Cert.discard_map, air_sem]

/-- A thread spawned for `atomics.ww` runs it on the captured arguments: the generated dispatcher runs
the same definition. -/
theorem dispatch_ww (c0 : Zig.Ptr) :
    runTask genC ((.ww c0) : Atomics.Tgt) = Atomics.dispatch (.ww c0) := by
  show (discard (genC "atomics.ww" [(Value.ptr c0)]) : Zig.ConcM Atomics.Tgt Unit) = _
  simp only [Atomics.dispatch, Cert.discard_map, air_sem]

theorem dispatch_le (t : Atomics.Tgt) : Lean.Order.PartialOrder.rel (runTask genC t) (Atomics.dispatch t) := by
  match t with
  | (.mpWriter c0) => exact rel_of_eq (dispatch_mpWriter c0)
  | (.mpWriterRelaxed c0) => exact rel_of_eq (dispatch_mpWriterRelaxed c0)
  | (.sb c0) => exact rel_of_eq (dispatch_sb c0)
  | (.push c0) => exact rel_of_eq (dispatch_push c0)
  | (.ww c0) => exact rel_of_eq (dispatch_ww c0)

/-- No global is `threadlocal`: a child starts with its function. -/
theorem tls_none : tlsOf program = [] := rfl

/-- Whole runs, children included: each run of the AIR semantics of the certified functions that has a
result, with every child run by the semantics too, has that result in the generated program. -/
theorem whole_sound (env : Zig.Env) (fuel : Nat) (o : Nat → Nat) (m₀ : Zig.Mem) (name : String)
    (args : List Value) {r : Except Zig.Error (Value × Zig.Mem)}
    (h : (Zig.Sched.run env (Sem.dispatch program table concTable) fuel o
      (runConc Atomics.Tgt program table concTable name args) m₀).run = some r) :
    (Zig.Sched.run env Atomics.dispatch fuel o (genC name args) m₀).run = some r :=
  program_le runConc_le_gen (fun t => by rw [tls_none]; exact dispatch_le t) env fuel o m₀ name args h

/-- `atomics.mpRelAcq`: every behaviour of its AIR run is the generated definition's. -/
theorem mpRelAcq_sound  :
    Lean.Order.PartialOrder.rel (runConc Atomics.Tgt program table concTable "atomics.mpRelAcq" [])
      ((fun v => (Value.ofExcept (fun x => (Value.int false 32 x)) v)) <$> Atomics.mpRelAcq ) := by
  have h := runConc_le_gen "atomics.mpRelAcq" []
  simp only [air_sem] at h
  exact h

/-- `atomics.mpRelaxed`: every behaviour of its AIR run is the generated definition's. -/
theorem mpRelaxed_sound  :
    Lean.Order.PartialOrder.rel (runConc Atomics.Tgt program table concTable "atomics.mpRelaxed" [])
      ((fun v => (Value.ofExcept (fun x => (Value.int false 32 x)) v)) <$> Atomics.mpRelaxed ) := by
  have h := runConc_le_gen "atomics.mpRelaxed" []
  simp only [air_sem] at h
  exact h

/-- `atomics.mpWriter` makes no certified call: its AIR semantics equals the generated definition. -/
theorem mpWriter_run (p0 : Zig.Ptr) :
    runConc Atomics.Tgt program table concTable "atomics.mpWriter" [(Value.ptr p0)] =
      (fun _ => Value.void) <$> Atomics.mpWriter p0 := by
  rw [runConc_of_lookup (by decide) lookup_mpWriter]
  exact mpWriter_step _ p0

/-- `atomics.mpWriterRelaxed` makes no certified call: its AIR semantics equals the generated definition. -/
theorem mpWriterRelaxed_run (p0 : Zig.Ptr) :
    runConc Atomics.Tgt program table concTable "atomics.mpWriterRelaxed" [(Value.ptr p0)] =
      (fun _ => Value.void) <$> Atomics.mpWriterRelaxed p0 := by
  rw [runConc_of_lookup (by decide) lookup_mpWriterRelaxed]
  exact mpWriterRelaxed_step _ p0

/-- `atomics.push` makes no certified call: its AIR semantics equals the generated definition. -/
theorem push_run (p0 : Zig.Ptr) :
    runConc Atomics.Tgt program table concTable "atomics.push" [(Value.ptr p0)] =
      (fun _ => Value.void) <$> Atomics.push p0 := by
  rw [runConc_of_lookup (by decide) lookup_push]
  exact push_step _ p0

/-- `atomics.sb` makes no certified call: its AIR semantics equals the generated definition. -/
theorem sb_run (p0 : Zig.Ptr) :
    runConc Atomics.Tgt program table concTable "atomics.sb" [(Value.ptr p0)] =
      (fun _ => Value.void) <$> Atomics.sb p0 := by
  rw [runConc_of_lookup (by decide) lookup_sb]
  exact sb_step _ p0

/-- `atomics.sbRelaxed`: every behaviour of its AIR run is the generated definition's. -/
theorem sbRelaxed_sound  :
    Lean.Order.PartialOrder.rel (runConc Atomics.Tgt program table concTable "atomics.sbRelaxed" [])
      ((fun v => (Value.ofExcept (fun x => (Value.int false 32 x)) v)) <$> Atomics.sbRelaxed ) := by
  have h := runConc_le_gen "atomics.sbRelaxed" []
  simp only [air_sem] at h
  exact h

/-- `atomics.stackPush`: every behaviour of its AIR run is the generated definition's. -/
theorem stackPush_sound  :
    Lean.Order.PartialOrder.rel (runConc Atomics.Tgt program table concTable "atomics.stackPush" [])
      ((fun v => (Value.ofExcept (fun x => (Value.int false 32 x)) v)) <$> Atomics.stackPush ) := by
  have h := runConc_le_gen "atomics.stackPush" []
  simp only [air_sem] at h
  exact h

/-- `atomics.twoPlusTwoW`: every behaviour of its AIR run is the generated definition's. -/
theorem twoPlusTwoW_sound  :
    Lean.Order.PartialOrder.rel (runConc Atomics.Tgt program table concTable "atomics.twoPlusTwoW" [])
      ((fun v => (Value.ofExcept (fun x => (Value.int false 32 x)) v)) <$> Atomics.twoPlusTwoW ) := by
  have h := runConc_le_gen "atomics.twoPlusTwoW" []
  simp only [air_sem] at h
  exact h

/-- `atomics.ww` makes no certified call: its AIR semantics equals the generated definition. -/
theorem ww_run (p0 : Zig.Ptr) :
    runConc Atomics.Tgt program table concTable "atomics.ww" [(Value.ptr p0)] =
      (fun _ => Value.void) <$> Atomics.ww p0 := by
  rw [runConc_of_lookup (by decide) lookup_ww]
  exact ww_step _ p0

/-! ## The exported functions

`<f>_raw` is the theorem of `<f>` about the function before every Canon rewrite. By function:

* `atomic.Value(u32).init` raw: an equality
* `atomics.mpRelAcq` raw: `⊑`
* `atomics.mpRelaxed` raw: `⊑`
* `atomics.mpWriter` raw: `⊑`
* `atomics.mpWriterRelaxed` raw: `⊑`
* `atomics.push` raw: `⊑`
* `atomics.sb` raw: `⊑`
* `atomics.sbRelaxed` raw: `⊑`
* `atomics.stackPush` raw: `≼`, up to illegal behaviour before
* `atomics.twoPlusTwoW` raw: `⊑`
* `atomics.ww` raw: `⊑`
-/

/-- `atomic.Value(u32).init` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_0 : Func :=
  { source_0 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 2, (.line 2)⟩,
    ⟨2, 3, .alloc⟩,
    ⟨3, 4, (.fieldPtr (.inst 2) 0)⟩,
    ⟨4, 2, (.store (.inst 3) (.inst 0))⟩,
    ⟨5, 2, (.line 2)⟩,
    ⟨6, 5, (.retLoad (.inst 2))⟩] }

/-- `atomics.mpRelAcq` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_1 : Func :=
  { source_1 with body :=
    #[⟨0, 1, (.line 2)⟩,
    ⟨1, 2, .alloc⟩,
    ⟨2, 1, (.store (.inst 1) (.int 3 (0 : Int)))⟩,
    ⟨3, 1, (.dbg (some "data") (some (.inst 1)))⟩,
    ⟨4, 1, (.line 3)⟩,
    ⟨5, 4, .alloc⟩,
    ⟨6, 1, (.line 3)⟩,
    ⟨7, 5, (.call (.func "atomic.Value(u32).init" false none) #[(.int 3 (0 : Int))])⟩,
    ⟨8, 1, (.store (.inst 5) (.inst 7))⟩,
    ⟨10, 1, (.dbg (some "flag") (some (.inst 5)))⟩,
    ⟨11, 1, (.line 4)⟩,
    ⟨12, 7, .alloc⟩,
    ⟨13, 8, (.fieldPtr (.inst 12) 0)⟩,
    ⟨14, 1, (.store (.inst 13) (.inst 1))⟩,
    ⟨15, 9, (.fieldPtr (.inst 12) 1)⟩,
    ⟨16, 1, (.store (.inst 15) (.inst 5))⟩,
    ⟨17, 1, (.dbg (some "c") (some (.inst 12)))⟩,
    ⟨18, 1, (.line 5)⟩,
    ⟨20, 10, (.aggregateInit #[(.inst 12)])⟩,
    ⟨22, 1, (.line 5)⟩,
    ⟨23, 11, (.call (.func "Thread.spawn__anon_ae7cf9c7699f" false (some "atomics.mpWriter")) #[(.agg 13 #[(.int 14 (16777216 : Int)), (.optNull 15)]), (.inst 20)])⟩,
    ⟨29, 16, (.try (.inst 23) #[⟨24, 17, (.errCode (.inst 23))⟩,
    ⟨25, 1, (.line 5)⟩,
    ⟨26, 18, (.bitcast false (.inst 24))⟩,
    ⟨27, 0, (.wrapErr (.inst 26))⟩,
    ⟨28, 19, (.ret (.inst 27))⟩])⟩,
    ⟨30, 20, .alloc⟩,
    ⟨31, 1, (.store (.inst 30) (.inst 29))⟩,
    ⟨32, 21, (.bitcast false (.inst 30))⟩,
    ⟨33, 1, (.dbg (some "h") (some (.inst 29)))⟩,
    ⟨34, 1, (.line 6)⟩,
    ⟨35, 3, (.block #[⟨36, 1, (.line 6)⟩,
    ⟨37, 22, (.bitcast false (.inst 5))⟩,
    ⟨38, 1, (.line 6)⟩,
    ⟨39, 3, (.block #[⟨40, 1, (.dbg (some "self") (some (.inst 37)))⟩,
    ⟨41, 1, (.dbg (some "order") (some (.enumTag 23 (2 : Int))))⟩,
    ⟨42, 24, .alloc⟩,
    ⟨43, 1, (.store (.inst 42) (.inst 37))⟩,
    ⟨44, 25, (.bitcast false (.inst 42))⟩,
    ⟨45, 1, (.line 2)⟩,
    ⟨46, 22, (.load (.inst 44))⟩,
    ⟨47, 26, (.fieldPtr (.inst 46) 0)⟩,
    ⟨48, 3, (.atomicLoad (.inst 47) .acquire)⟩,
    ⟨49, 1, (.line 2)⟩,
    ⟨50, 19, (.br 39 (.inst 48))⟩])⟩,
    ⟨51, 27, (.cmp .eq (.inst 39) (.int 3 (1 : Int)))⟩,
    ⟨55, 19, (.condBr (.inst 51) #[⟨52, 3, (.load (.inst 1))⟩,
    ⟨53, 19, (.br 35 (.inst 52))⟩] #[⟨54, 19, (.br 35 (.int 3 (0 : Int)))⟩])⟩])⟩,
    ⟨56, 1, (.dbg (some "r") (some (.inst 35)))⟩,
    ⟨57, 1, (.line 7)⟩,
    ⟨58, 16, (.load (.inst 32))⟩,
    ⟨59, 1, (.line 7)⟩,
    ⟨60, 1, (.call (.func "Thread.join" false none) #[(.inst 58)])⟩,
    ⟨61, 1, (.line 8)⟩,
    ⟨62, 0, (.wrapErrPayload (.inst 35))⟩,
    ⟨63, 19, (.ret (.inst 62))⟩] }

/-- `atomics.mpRelaxed` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_2 : Func :=
  { source_2 with body :=
    #[⟨0, 1, (.line 2)⟩,
    ⟨1, 2, .alloc⟩,
    ⟨2, 1, (.store (.inst 1) (.int 3 (0 : Int)))⟩,
    ⟨3, 1, (.dbg (some "data") (some (.inst 1)))⟩,
    ⟨4, 1, (.line 3)⟩,
    ⟨5, 4, .alloc⟩,
    ⟨6, 1, (.line 3)⟩,
    ⟨7, 5, (.call (.func "atomic.Value(u32).init" false none) #[(.int 3 (0 : Int))])⟩,
    ⟨8, 1, (.store (.inst 5) (.inst 7))⟩,
    ⟨10, 1, (.dbg (some "flag") (some (.inst 5)))⟩,
    ⟨11, 1, (.line 4)⟩,
    ⟨12, 7, .alloc⟩,
    ⟨13, 8, (.fieldPtr (.inst 12) 0)⟩,
    ⟨14, 1, (.store (.inst 13) (.inst 1))⟩,
    ⟨15, 9, (.fieldPtr (.inst 12) 1)⟩,
    ⟨16, 1, (.store (.inst 15) (.inst 5))⟩,
    ⟨17, 1, (.dbg (some "c") (some (.inst 12)))⟩,
    ⟨18, 1, (.line 5)⟩,
    ⟨20, 10, (.aggregateInit #[(.inst 12)])⟩,
    ⟨22, 1, (.line 5)⟩,
    ⟨23, 11, (.call (.func "Thread.spawn__anon_4c903273ea32" false (some "atomics.mpWriterRelaxed")) #[(.agg 13 #[(.int 14 (16777216 : Int)), (.optNull 15)]), (.inst 20)])⟩,
    ⟨29, 16, (.try (.inst 23) #[⟨24, 17, (.errCode (.inst 23))⟩,
    ⟨25, 1, (.line 5)⟩,
    ⟨26, 18, (.bitcast false (.inst 24))⟩,
    ⟨27, 0, (.wrapErr (.inst 26))⟩,
    ⟨28, 19, (.ret (.inst 27))⟩])⟩,
    ⟨30, 20, .alloc⟩,
    ⟨31, 1, (.store (.inst 30) (.inst 29))⟩,
    ⟨32, 21, (.bitcast false (.inst 30))⟩,
    ⟨33, 1, (.dbg (some "h") (some (.inst 29)))⟩,
    ⟨34, 1, (.line 6)⟩,
    ⟨35, 3, (.block #[⟨36, 1, (.line 6)⟩,
    ⟨37, 22, (.bitcast false (.inst 5))⟩,
    ⟨38, 1, (.line 6)⟩,
    ⟨39, 3, (.block #[⟨40, 1, (.dbg (some "self") (some (.inst 37)))⟩,
    ⟨41, 1, (.dbg (some "order") (some (.enumTag 23 (1 : Int))))⟩,
    ⟨42, 24, .alloc⟩,
    ⟨43, 1, (.store (.inst 42) (.inst 37))⟩,
    ⟨44, 25, (.bitcast false (.inst 42))⟩,
    ⟨45, 1, (.line 2)⟩,
    ⟨46, 22, (.load (.inst 44))⟩,
    ⟨47, 26, (.fieldPtr (.inst 46) 0)⟩,
    ⟨48, 3, (.atomicLoad (.inst 47) .monotonic)⟩,
    ⟨49, 1, (.line 2)⟩,
    ⟨50, 19, (.br 39 (.inst 48))⟩])⟩,
    ⟨51, 27, (.cmp .eq (.inst 39) (.int 3 (1 : Int)))⟩,
    ⟨55, 19, (.condBr (.inst 51) #[⟨52, 3, (.load (.inst 1))⟩,
    ⟨53, 19, (.br 35 (.inst 52))⟩] #[⟨54, 19, (.br 35 (.int 3 (0 : Int)))⟩])⟩])⟩,
    ⟨56, 1, (.dbg (some "r") (some (.inst 35)))⟩,
    ⟨57, 1, (.line 7)⟩,
    ⟨58, 16, (.load (.inst 32))⟩,
    ⟨59, 1, (.line 7)⟩,
    ⟨60, 1, (.call (.func "Thread.join" false none) #[(.inst 58)])⟩,
    ⟨61, 1, (.line 8)⟩,
    ⟨62, 0, (.wrapErrPayload (.inst 35))⟩,
    ⟨63, 19, (.ret (.inst 62))⟩] }

/-- `atomics.mpWriter` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_3 : Func :=
  { source_3 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 2, .alloc⟩,
    ⟨2, 1, (.store (.inst 1) (.inst 0))⟩,
    ⟨3, 3, (.bitcast false (.inst 1))⟩,
    ⟨4, 1, (.line 2)⟩,
    ⟨5, 0, (.load (.inst 3))⟩,
    ⟨6, 4, (.fieldPtr (.inst 5) 0)⟩,
    ⟨7, 5, (.load (.inst 6))⟩,
    ⟨8, 1, (.store (.inst 7) (.int 6 (42 : Int)))⟩,
    ⟨9, 1, (.line 3)⟩,
    ⟨10, 0, (.load (.inst 3))⟩,
    ⟨11, 7, (.fieldPtr (.inst 10) 1)⟩,
    ⟨12, 1, (.line 3)⟩,
    ⟨13, 8, (.load (.inst 11))⟩,
    ⟨14, 1, (.line 3)⟩,
    ⟨15, 1, (.block #[⟨16, 1, (.dbg (some "self") (some (.inst 13)))⟩,
    ⟨17, 1, (.dbg (some "value") (some (.int 6 (1 : Int))))⟩,
    ⟨18, 1, (.dbg (some "order") (some (.enumTag 9 (3 : Int))))⟩,
    ⟨19, 7, .alloc⟩,
    ⟨20, 1, (.store (.inst 19) (.inst 13))⟩,
    ⟨21, 10, (.bitcast false (.inst 19))⟩,
    ⟨22, 1, (.line 2)⟩,
    ⟨23, 8, (.load (.inst 21))⟩,
    ⟨24, 5, (.fieldPtr (.inst 23) 0)⟩,
    ⟨25, 1, (.atomicStore (.inst 24) (.int 6 (1 : Int)) .release)⟩,
    ⟨26, 11, (.br 15 .void)⟩])⟩,
    ⟨27, 11, (.ret .void)⟩] }

/-- `atomics.mpWriterRelaxed` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_4 : Func :=
  { source_4 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 2, .alloc⟩,
    ⟨2, 1, (.store (.inst 1) (.inst 0))⟩,
    ⟨3, 3, (.bitcast false (.inst 1))⟩,
    ⟨4, 1, (.line 2)⟩,
    ⟨5, 0, (.load (.inst 3))⟩,
    ⟨6, 4, (.fieldPtr (.inst 5) 0)⟩,
    ⟨7, 5, (.load (.inst 6))⟩,
    ⟨8, 1, (.store (.inst 7) (.int 6 (42 : Int)))⟩,
    ⟨9, 1, (.line 3)⟩,
    ⟨10, 0, (.load (.inst 3))⟩,
    ⟨11, 7, (.fieldPtr (.inst 10) 1)⟩,
    ⟨12, 1, (.line 3)⟩,
    ⟨13, 8, (.load (.inst 11))⟩,
    ⟨14, 1, (.line 3)⟩,
    ⟨15, 1, (.block #[⟨16, 1, (.dbg (some "self") (some (.inst 13)))⟩,
    ⟨17, 1, (.dbg (some "value") (some (.int 6 (1 : Int))))⟩,
    ⟨18, 1, (.dbg (some "order") (some (.enumTag 9 (1 : Int))))⟩,
    ⟨19, 7, .alloc⟩,
    ⟨20, 1, (.store (.inst 19) (.inst 13))⟩,
    ⟨21, 10, (.bitcast false (.inst 19))⟩,
    ⟨22, 1, (.line 2)⟩,
    ⟨23, 8, (.load (.inst 21))⟩,
    ⟨24, 5, (.fieldPtr (.inst 23) 0)⟩,
    ⟨25, 1, (.atomicStore (.inst 24) (.int 6 (1 : Int)) .monotonic)⟩,
    ⟨26, 11, (.br 15 .void)⟩])⟩,
    ⟨27, 11, (.ret .void)⟩] }

/-- `atomics.push` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_5 : Func :=
  { source_5 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 2, .alloc⟩,
    ⟨2, 1, (.store (.inst 1) (.inst 0))⟩,
    ⟨3, 3, (.bitcast false (.inst 1))⟩,
    ⟨4, 1, (.line 2)⟩,
    ⟨5, 4, .alloc⟩,
    ⟨6, 1, (.line 2)⟩,
    ⟨7, 0, (.load (.inst 3))⟩,
    ⟨8, 5, (.fieldPtr (.inst 7) 0)⟩,
    ⟨9, 1, (.line 2)⟩,
    ⟨10, 6, (.load (.inst 8))⟩,
    ⟨11, 7, (.fieldPtr (.inst 10) 0)⟩,
    ⟨12, 1, (.line 2)⟩,
    ⟨13, 8, (.bitcast false (.inst 11))⟩,
    ⟨14, 1, (.line 2)⟩,
    ⟨15, 9, (.block #[⟨16, 1, (.dbg (some "self") (some (.inst 13)))⟩,
    ⟨17, 1, (.dbg (some "order") (some (.enumTag 10 (1 : Int))))⟩,
    ⟨18, 11, .alloc⟩,
    ⟨19, 1, (.store (.inst 18) (.inst 13))⟩,
    ⟨20, 12, (.bitcast false (.inst 18))⟩,
    ⟨21, 1, (.line 2)⟩,
    ⟨22, 8, (.load (.inst 20))⟩,
    ⟨23, 13, (.fieldPtr (.inst 22) 0)⟩,
    ⟨24, 9, (.atomicLoad (.inst 23) .monotonic)⟩,
    ⟨25, 1, (.line 2)⟩,
    ⟨26, 14, (.br 15 (.inst 24))⟩])⟩,
    ⟨27, 1, (.store (.inst 5) (.inst 15))⟩,
    ⟨29, 1, (.dbg (some "h") (some (.inst 5)))⟩,
    ⟨30, 1, (.block #[⟨31, 14, (.loop #[⟨33, 1, (.line 3)⟩,
    ⟨35, 1, (.line 4)⟩,
    ⟨36, 0, (.load (.inst 3))⟩,
    ⟨37, 5, (.fieldPtr (.inst 36) 0)⟩,
    ⟨38, 1, (.line 4)⟩,
    ⟨39, 6, (.load (.inst 37))⟩,
    ⟨40, 15, (.fieldPtr (.inst 39) 1)⟩,
    ⟨41, 1, (.line 4)⟩,
    ⟨42, 0, (.load (.inst 3))⟩,
    ⟨43, 4, (.fieldPtr (.inst 42) 1)⟩,
    ⟨44, 9, (.load (.inst 43))⟩,
    ⟨45, 1, (.line 4)⟩,
    ⟨46, 16, (.intCast false (.inst 44))⟩,
    ⟨47, 17, (.cmp .lt (.inst 46) (.int 16 (3 : Int)))⟩,
    ⟨50, 1, (.block #[⟨51, 14, (.condBr (.inst 47) #[⟨52, 14, (.br 50 .void)⟩] #[⟨48, 14, (.call (.func "debug.FullPanic((function 'defaultPanic')).outOfBounds" true none) #[(.inst 46), (.int 16 (3 : Int))])⟩,
    ⟨49, 14, .unreach⟩])⟩])⟩,
    ⟨53, 4, (.elemPtr (.inst 40) (.inst 46))⟩,
    ⟨54, 9, (.load (.inst 5))⟩,
    ⟨55, 1, (.store (.inst 53) (.inst 54))⟩,
    ⟨56, 1, (.line 5)⟩,
    ⟨57, 9, (.block #[⟨58, 1, (.line 5)⟩,
    ⟨59, 0, (.load (.inst 3))⟩,
    ⟨60, 5, (.fieldPtr (.inst 59) 0)⟩,
    ⟨61, 1, (.line 5)⟩,
    ⟨62, 6, (.load (.inst 60))⟩,
    ⟨63, 7, (.fieldPtr (.inst 62) 0)⟩,
    ⟨64, 1, (.line 5)⟩,
    ⟨65, 9, (.load (.inst 5))⟩,
    ⟨66, 1, (.line 5)⟩,
    ⟨67, 0, (.load (.inst 3))⟩,
    ⟨68, 4, (.fieldPtr (.inst 67) 1)⟩,
    ⟨69, 9, (.load (.inst 68))⟩,
    ⟨70, 1, (.line 5)⟩,
    ⟨71, 19, (.block #[⟨72, 1, (.dbg (some "self") (some (.inst 63)))⟩,
    ⟨73, 1, (.dbg (some "expected_value") (some (.inst 65)))⟩,
    ⟨74, 1, (.dbg (some "new_value") (some (.inst 69)))⟩,
    ⟨75, 1, (.dbg (some "success_order") (some (.enumTag 10 (3 : Int))))⟩,
    ⟨76, 1, (.dbg (some "fail_order") (some (.enumTag 10 (1 : Int))))⟩,
    ⟨77, 20, .alloc⟩,
    ⟨78, 1, (.store (.inst 77) (.inst 63))⟩,
    ⟨79, 21, (.bitcast false (.inst 77))⟩,
    ⟨80, 1, (.line 8)⟩,
    ⟨81, 7, (.load (.inst 79))⟩,
    ⟨82, 4, (.fieldPtr (.inst 81) 0)⟩,
    ⟨83, 19, (.cmpxchg true (.inst 82) (.inst 65) (.inst 69) .release .monotonic)⟩,
    ⟨84, 1, (.line 8)⟩,
    ⟨85, 14, (.br 71 (.inst 83))⟩])⟩,
    ⟨86, 17, (.isNonNull (.inst 71))⟩,
    ⟨90, 14, (.condBr (.inst 86) #[⟨87, 9, (.optPayload (.inst 71))⟩,
    ⟨88, 14, (.br 57 (.inst 87))⟩] #[⟨89, 14, (.br 30 .void)⟩])⟩])⟩,
    ⟨91, 1, (.store (.inst 5) (.inst 57))⟩,
    ⟨92, 1, (.line 6)⟩,
    ⟨93, 1, (.dbg none none)⟩,
    ⟨96, 14, (.repeat 31)⟩])⟩])⟩,
    ⟨97, 14, (.ret .void)⟩] }

/-- `atomics.sb` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_6 : Func :=
  { source_6 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 2, .alloc⟩,
    ⟨2, 1, (.store (.inst 1) (.inst 0))⟩,
    ⟨3, 3, (.bitcast false (.inst 1))⟩,
    ⟨4, 1, (.line 2)⟩,
    ⟨5, 0, (.load (.inst 3))⟩,
    ⟨6, 4, (.fieldPtr (.inst 5) 0)⟩,
    ⟨7, 1, (.line 2)⟩,
    ⟨8, 5, (.load (.inst 6))⟩,
    ⟨9, 1, (.line 2)⟩,
    ⟨10, 1, (.block #[⟨11, 1, (.dbg (some "self") (some (.inst 8)))⟩,
    ⟨12, 1, (.dbg (some "value") (some (.int 6 (1 : Int))))⟩,
    ⟨13, 1, (.dbg (some "order") (some (.enumTag 7 (1 : Int))))⟩,
    ⟨14, 4, .alloc⟩,
    ⟨15, 1, (.store (.inst 14) (.inst 8))⟩,
    ⟨16, 8, (.bitcast false (.inst 14))⟩,
    ⟨17, 1, (.line 2)⟩,
    ⟨18, 5, (.load (.inst 16))⟩,
    ⟨19, 9, (.fieldPtr (.inst 18) 0)⟩,
    ⟨20, 1, (.atomicStore (.inst 19) (.int 6 (1 : Int)) .monotonic)⟩,
    ⟨21, 10, (.br 10 .void)⟩])⟩,
    ⟨22, 1, (.line 3)⟩,
    ⟨23, 0, (.load (.inst 3))⟩,
    ⟨24, 11, (.fieldPtr (.inst 23) 2)⟩,
    ⟨25, 9, (.load (.inst 24))⟩,
    ⟨26, 1, (.line 3)⟩,
    ⟨27, 0, (.load (.inst 3))⟩,
    ⟨28, 4, (.fieldPtr (.inst 27) 1)⟩,
    ⟨29, 1, (.line 3)⟩,
    ⟨30, 5, (.load (.inst 28))⟩,
    ⟨31, 12, (.bitcast false (.inst 30))⟩,
    ⟨32, 1, (.line 3)⟩,
    ⟨33, 6, (.block #[⟨34, 1, (.dbg (some "self") (some (.inst 31)))⟩,
    ⟨35, 1, (.dbg (some "order") (some (.enumTag 7 (1 : Int))))⟩,
    ⟨36, 13, .alloc⟩,
    ⟨37, 1, (.store (.inst 36) (.inst 31))⟩,
    ⟨38, 14, (.bitcast false (.inst 36))⟩,
    ⟨39, 1, (.line 2)⟩,
    ⟨40, 12, (.load (.inst 38))⟩,
    ⟨41, 15, (.fieldPtr (.inst 40) 0)⟩,
    ⟨42, 6, (.atomicLoad (.inst 41) .monotonic)⟩,
    ⟨43, 1, (.line 2)⟩,
    ⟨44, 10, (.br 33 (.inst 42))⟩])⟩,
    ⟨45, 1, (.store (.inst 25) (.inst 33))⟩,
    ⟨46, 10, (.ret .void)⟩] }

/-- `atomics.sbRelaxed` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_7 : Func :=
  { source_7 with body :=
    #[⟨0, 1, (.line 2)⟩,
    ⟨1, 2, .alloc⟩,
    ⟨2, 1, (.line 2)⟩,
    ⟨3, 3, (.call (.func "atomic.Value(u32).init" false none) #[(.int 5 (0 : Int))])⟩,
    ⟨4, 1, (.store (.inst 1) (.inst 3))⟩,
    ⟨6, 1, (.dbg (some "x") (some (.inst 1)))⟩,
    ⟨7, 1, (.line 3)⟩,
    ⟨8, 2, .alloc⟩,
    ⟨9, 1, (.line 3)⟩,
    ⟨10, 3, (.call (.func "atomic.Value(u32).init" false none) #[(.int 5 (0 : Int))])⟩,
    ⟨11, 1, (.store (.inst 8) (.inst 10))⟩,
    ⟨13, 1, (.dbg (some "y") (some (.inst 8)))⟩,
    ⟨14, 1, (.line 4)⟩,
    ⟨15, 6, .alloc⟩,
    ⟨16, 1, (.store (.inst 15) (.int 5 (0 : Int)))⟩,
    ⟨17, 1, (.dbg (some "r1") (some (.inst 15)))⟩,
    ⟨18, 1, (.line 5)⟩,
    ⟨19, 6, .alloc⟩,
    ⟨20, 1, (.store (.inst 19) (.int 5 (0 : Int)))⟩,
    ⟨21, 1, (.dbg (some "r2") (some (.inst 19)))⟩,
    ⟨22, 1, (.line 6)⟩,
    ⟨23, 7, .alloc⟩,
    ⟨24, 8, (.fieldPtr (.inst 23) 0)⟩,
    ⟨25, 1, (.store (.inst 24) (.inst 1))⟩,
    ⟨26, 8, (.fieldPtr (.inst 23) 1)⟩,
    ⟨27, 1, (.store (.inst 26) (.inst 8))⟩,
    ⟨28, 9, (.fieldPtr (.inst 23) 2)⟩,
    ⟨29, 1, (.store (.inst 28) (.inst 15))⟩,
    ⟨30, 1, (.dbg (some "c1") (some (.inst 23)))⟩,
    ⟨31, 1, (.line 7)⟩,
    ⟨32, 7, .alloc⟩,
    ⟨33, 8, (.fieldPtr (.inst 32) 0)⟩,
    ⟨34, 1, (.store (.inst 33) (.inst 8))⟩,
    ⟨35, 8, (.fieldPtr (.inst 32) 1)⟩,
    ⟨36, 1, (.store (.inst 35) (.inst 1))⟩,
    ⟨37, 9, (.fieldPtr (.inst 32) 2)⟩,
    ⟨38, 1, (.store (.inst 37) (.inst 19))⟩,
    ⟨39, 1, (.dbg (some "c2") (some (.inst 32)))⟩,
    ⟨40, 1, (.line 8)⟩,
    ⟨42, 10, (.aggregateInit #[(.inst 23)])⟩,
    ⟨44, 1, (.line 8)⟩,
    ⟨45, 11, (.call (.func "Thread.spawn__anon_f596b82cf015" false (some "atomics.sb")) #[(.agg 13 #[(.int 14 (16777216 : Int)), (.optNull 15)]), (.inst 42)])⟩,
    ⟨51, 16, (.try (.inst 45) #[⟨46, 17, (.errCode (.inst 45))⟩,
    ⟨47, 1, (.line 8)⟩,
    ⟨48, 18, (.bitcast false (.inst 46))⟩,
    ⟨49, 0, (.wrapErr (.inst 48))⟩,
    ⟨50, 19, (.ret (.inst 49))⟩])⟩,
    ⟨52, 20, .alloc⟩,
    ⟨53, 1, (.store (.inst 52) (.inst 51))⟩,
    ⟨54, 21, (.bitcast false (.inst 52))⟩,
    ⟨55, 1, (.dbg (some "h1") (some (.inst 51)))⟩,
    ⟨56, 1, (.line 10)⟩,
    ⟨58, 10, (.aggregateInit #[(.inst 32)])⟩,
    ⟨60, 1, (.line 10)⟩,
    ⟨61, 11, (.call (.func "Thread.spawn__anon_f596b82cf015" false (some "atomics.sb")) #[(.agg 13 #[(.int 14 (16777216 : Int)), (.optNull 15)]), (.inst 58)])⟩,
    ⟨71, 16, (.try (.inst 61) #[⟨62, 17, (.errCode (.inst 61))⟩,
    ⟨63, 1, (.line 9)⟩,
    ⟨64, 16, (.load (.inst 54))⟩,
    ⟨65, 1, (.line 9)⟩,
    ⟨66, 1, (.call (.func "Thread.join" false none) #[(.inst 64)])⟩,
    ⟨67, 1, (.line 10)⟩,
    ⟨68, 18, (.bitcast false (.inst 62))⟩,
    ⟨69, 0, (.wrapErr (.inst 68))⟩,
    ⟨70, 19, (.ret (.inst 69))⟩])⟩,
    ⟨72, 20, .alloc⟩,
    ⟨73, 1, (.store (.inst 72) (.inst 71))⟩,
    ⟨74, 21, (.bitcast false (.inst 72))⟩,
    ⟨75, 1, (.dbg (some "h2") (some (.inst 71)))⟩,
    ⟨76, 1, (.line 11)⟩,
    ⟨77, 16, (.load (.inst 54))⟩,
    ⟨78, 1, (.line 11)⟩,
    ⟨79, 1, (.call (.func "Thread.join" false none) #[(.inst 77)])⟩,
    ⟨80, 1, (.line 12)⟩,
    ⟨81, 16, (.load (.inst 74))⟩,
    ⟨82, 1, (.line 12)⟩,
    ⟨83, 1, (.call (.func "Thread.join" false none) #[(.inst 81)])⟩,
    ⟨84, 1, (.line 13)⟩,
    ⟨85, 5, (.load (.inst 15))⟩,
    ⟨86, 5, (.load (.inst 19))⟩,
    ⟨87, 1, (.line 13)⟩,
    ⟨88, 5, (.shift .shl (.inst 86) (.int 23 (1 : Int)))⟩,
    ⟨89, 5, (.bit .or (.inst 85) (.inst 88))⟩,
    ⟨90, 1, (.line 13)⟩,
    ⟨91, 0, (.wrapErrPayload (.inst 89))⟩,
    ⟨92, 19, (.ret (.inst 91))⟩] }

/-- `atomics.stackPush` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_8 : Func :=
  { source_8 with body :=
    #[⟨0, 1, (.line 2)⟩,
    ⟨1, 2, .alloc⟩,
    ⟨2, 3, (.fieldPtr (.inst 1) 0)⟩,
    ⟨3, 1, (.line 2)⟩,
    ⟨4, 4, (.call (.func "atomic.Value(u32).init" false none) #[(.int 6 (0 : Int))])⟩,
    ⟨5, 1, (.store (.inst 2) (.inst 4))⟩,
    ⟨6, 7, (.fieldPtr (.inst 1) 1)⟩,
    ⟨7, 8, (.elemPtr (.inst 6) (.int 9 (0 : Int)))⟩,
    ⟨8, 1, (.store (.inst 7) (.int 6 (0 : Int)))⟩,
    ⟨9, 8, (.elemPtr (.inst 6) (.int 9 (1 : Int)))⟩,
    ⟨10, 1, (.store (.inst 9) (.int 6 (0 : Int)))⟩,
    ⟨11, 8, (.elemPtr (.inst 6) (.int 9 (2 : Int)))⟩,
    ⟨12, 1, (.store (.inst 11) (.int 6 (0 : Int)))⟩,
    ⟨13, 1, (.dbg (some "s") (some (.inst 1)))⟩,
    ⟨14, 1, (.line 3)⟩,
    ⟨15, 10, .alloc⟩,
    ⟨16, 11, (.fieldPtr (.inst 15) 0)⟩,
    ⟨17, 1, (.store (.inst 16) (.inst 1))⟩,
    ⟨18, 8, (.fieldPtr (.inst 15) 1)⟩,
    ⟨19, 1, (.store (.inst 18) (.int 6 (1 : Int)))⟩,
    ⟨20, 1, (.dbg (some "c1") (some (.inst 15)))⟩,
    ⟨21, 1, (.line 4)⟩,
    ⟨22, 10, .alloc⟩,
    ⟨23, 11, (.fieldPtr (.inst 22) 0)⟩,
    ⟨24, 1, (.store (.inst 23) (.inst 1))⟩,
    ⟨25, 8, (.fieldPtr (.inst 22) 1)⟩,
    ⟨26, 1, (.store (.inst 25) (.int 6 (2 : Int)))⟩,
    ⟨27, 1, (.dbg (some "c2") (some (.inst 22)))⟩,
    ⟨28, 1, (.line 5)⟩,
    ⟨30, 12, (.aggregateInit #[(.inst 15)])⟩,
    ⟨32, 1, (.line 5)⟩,
    ⟨33, 13, (.call (.func "Thread.spawn__anon_26267c27c875" false (some "atomics.push")) #[(.agg 15 #[(.int 9 (16777216 : Int)), (.optNull 16)]), (.inst 30)])⟩,
    ⟨39, 17, (.try (.inst 33) #[⟨34, 18, (.errCode (.inst 33))⟩,
    ⟨35, 1, (.line 5)⟩,
    ⟨36, 19, (.bitcast false (.inst 34))⟩,
    ⟨37, 0, (.wrapErr (.inst 36))⟩,
    ⟨38, 20, (.ret (.inst 37))⟩])⟩,
    ⟨40, 21, .alloc⟩,
    ⟨41, 1, (.store (.inst 40) (.inst 39))⟩,
    ⟨42, 22, (.bitcast false (.inst 40))⟩,
    ⟨43, 1, (.dbg (some "h1") (some (.inst 39)))⟩,
    ⟨44, 1, (.line 7)⟩,
    ⟨46, 12, (.aggregateInit #[(.inst 22)])⟩,
    ⟨48, 1, (.line 7)⟩,
    ⟨49, 13, (.call (.func "Thread.spawn__anon_26267c27c875" false (some "atomics.push")) #[(.agg 15 #[(.int 9 (16777216 : Int)), (.optNull 16)]), (.inst 46)])⟩,
    ⟨59, 17, (.try (.inst 49) #[⟨50, 18, (.errCode (.inst 49))⟩,
    ⟨51, 1, (.line 6)⟩,
    ⟨52, 17, (.load (.inst 42))⟩,
    ⟨53, 1, (.line 6)⟩,
    ⟨54, 1, (.call (.func "Thread.join" false none) #[(.inst 52)])⟩,
    ⟨55, 1, (.line 7)⟩,
    ⟨56, 19, (.bitcast false (.inst 50))⟩,
    ⟨57, 0, (.wrapErr (.inst 56))⟩,
    ⟨58, 20, (.ret (.inst 57))⟩])⟩,
    ⟨60, 21, .alloc⟩,
    ⟨61, 1, (.store (.inst 60) (.inst 59))⟩,
    ⟨62, 22, (.bitcast false (.inst 60))⟩,
    ⟨63, 1, (.dbg (some "h2") (some (.inst 59)))⟩,
    ⟨64, 1, (.line 8)⟩,
    ⟨65, 17, (.load (.inst 42))⟩,
    ⟨66, 1, (.line 8)⟩,
    ⟨67, 1, (.call (.func "Thread.join" false none) #[(.inst 65)])⟩,
    ⟨68, 1, (.line 9)⟩,
    ⟨69, 17, (.load (.inst 62))⟩,
    ⟨70, 1, (.line 9)⟩,
    ⟨71, 1, (.call (.func "Thread.join" false none) #[(.inst 69)])⟩,
    ⟨72, 1, (.line 10)⟩,
    ⟨73, 3, (.fieldPtr (.inst 1) 0)⟩,
    ⟨74, 1, (.line 10)⟩,
    ⟨75, 24, (.bitcast false (.inst 73))⟩,
    ⟨76, 1, (.line 10)⟩,
    ⟨77, 6, (.block #[⟨78, 1, (.dbg (some "self") (some (.inst 75)))⟩,
    ⟨79, 1, (.dbg (some "order") (some (.enumTag 25 (2 : Int))))⟩,
    ⟨80, 26, .alloc⟩,
    ⟨81, 1, (.store (.inst 80) (.inst 75))⟩,
    ⟨82, 27, (.bitcast false (.inst 80))⟩,
    ⟨83, 1, (.line 2)⟩,
    ⟨84, 24, (.load (.inst 82))⟩,
    ⟨85, 28, (.fieldPtr (.inst 84) 0)⟩,
    ⟨86, 6, (.atomicLoad (.inst 85) .acquire)⟩,
    ⟨87, 1, (.line 2)⟩,
    ⟨88, 20, (.br 77 (.inst 86))⟩])⟩,
    ⟨89, 1, (.dbg (some "top") (some (.inst 77)))⟩,
    ⟨90, 1, (.line 11)⟩,
    ⟨91, 6, (.arith .mul .checked (.int 6 (100 : Int)) (.inst 77))⟩,
    ⟨92, 1, (.line 11)⟩,
    ⟨93, 7, (.fieldPtr (.inst 1) 1)⟩,
    ⟨94, 1, (.line 11)⟩,
    ⟨95, 9, (.intCast false (.inst 77))⟩,
    ⟨96, 29, (.cmp .lt (.inst 95) (.int 9 (3 : Int)))⟩,
    ⟨99, 1, (.block #[⟨100, 20, (.condBr (.inst 96) #[⟨101, 20, (.br 99 .void)⟩] #[⟨97, 20, (.call (.func "debug.FullPanic((function 'defaultPanic')).outOfBounds" true none) #[(.inst 95), (.int 9 (3 : Int))])⟩,
    ⟨98, 20, .unreach⟩])⟩])⟩,
    ⟨102, 8, (.elemPtr (.inst 93) (.inst 95))⟩,
    ⟨103, 6, (.load (.inst 102))⟩,
    ⟨104, 1, (.line 11)⟩,
    ⟨105, 6, (.arith .mul .checked (.int 6 (10 : Int)) (.inst 103))⟩,
    ⟨106, 1, (.line 11)⟩,
    ⟨107, 6, (.arith .add .checked (.inst 91) (.inst 105))⟩,
    ⟨108, 1, (.line 11)⟩,
    ⟨109, 7, (.fieldPtr (.inst 1) 1)⟩,
    ⟨110, 1, (.line 11)⟩,
    ⟨111, 7, (.fieldPtr (.inst 1) 1)⟩,
    ⟨112, 1, (.line 11)⟩,
    ⟨113, 9, (.intCast false (.inst 77))⟩,
    ⟨114, 29, (.cmp .lt (.inst 113) (.int 9 (3 : Int)))⟩,
    ⟨117, 1, (.block #[⟨118, 20, (.condBr (.inst 114) #[⟨119, 20, (.br 117 .void)⟩] #[⟨115, 20, (.call (.func "debug.FullPanic((function 'defaultPanic')).outOfBounds" true none) #[(.inst 113), (.int 9 (3 : Int))])⟩,
    ⟨116, 20, .unreach⟩])⟩])⟩,
    ⟨120, 8, (.elemPtr (.inst 111) (.inst 113))⟩,
    ⟨121, 6, (.load (.inst 120))⟩,
    ⟨122, 1, (.line 11)⟩,
    ⟨123, 9, (.intCast false (.inst 121))⟩,
    ⟨124, 29, (.cmp .lt (.inst 123) (.int 9 (3 : Int)))⟩,
    ⟨127, 1, (.block #[⟨128, 20, (.condBr (.inst 124) #[⟨129, 20, (.br 127 .void)⟩] #[⟨125, 20, (.call (.func "debug.FullPanic((function 'defaultPanic')).outOfBounds" true none) #[(.inst 123), (.int 9 (3 : Int))])⟩,
    ⟨126, 20, .unreach⟩])⟩])⟩,
    ⟨130, 8, (.elemPtr (.inst 109) (.inst 123))⟩,
    ⟨131, 6, (.load (.inst 130))⟩,
    ⟨132, 1, (.line 11)⟩,
    ⟨133, 6, (.arith .add .checked (.inst 107) (.inst 131))⟩,
    ⟨134, 1, (.line 11)⟩,
    ⟨135, 0, (.wrapErrPayload (.inst 133))⟩,
    ⟨136, 20, (.ret (.inst 135))⟩] }

/-- `atomics.twoPlusTwoW` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_9 : Func :=
  { source_9 with body :=
    #[⟨0, 1, (.line 2)⟩,
    ⟨1, 2, .alloc⟩,
    ⟨2, 1, (.line 2)⟩,
    ⟨3, 3, (.call (.func "atomic.Value(u32).init" false none) #[(.int 5 (0 : Int))])⟩,
    ⟨4, 1, (.store (.inst 1) (.inst 3))⟩,
    ⟨6, 1, (.dbg (some "x") (some (.inst 1)))⟩,
    ⟨7, 1, (.line 3)⟩,
    ⟨8, 2, .alloc⟩,
    ⟨9, 1, (.line 3)⟩,
    ⟨10, 3, (.call (.func "atomic.Value(u32).init" false none) #[(.int 5 (0 : Int))])⟩,
    ⟨11, 1, (.store (.inst 8) (.inst 10))⟩,
    ⟨13, 1, (.dbg (some "y") (some (.inst 8)))⟩,
    ⟨14, 1, (.line 4)⟩,
    ⟨15, 6, .alloc⟩,
    ⟨16, 7, (.fieldPtr (.inst 15) 0)⟩,
    ⟨17, 1, (.store (.inst 16) (.inst 1))⟩,
    ⟨18, 7, (.fieldPtr (.inst 15) 1)⟩,
    ⟨19, 1, (.store (.inst 18) (.inst 8))⟩,
    ⟨20, 1, (.dbg (some "c1") (some (.inst 15)))⟩,
    ⟨21, 1, (.line 5)⟩,
    ⟨22, 6, .alloc⟩,
    ⟨23, 7, (.fieldPtr (.inst 22) 0)⟩,
    ⟨24, 1, (.store (.inst 23) (.inst 8))⟩,
    ⟨25, 7, (.fieldPtr (.inst 22) 1)⟩,
    ⟨26, 1, (.store (.inst 25) (.inst 1))⟩,
    ⟨27, 1, (.dbg (some "c2") (some (.inst 22)))⟩,
    ⟨28, 1, (.line 6)⟩,
    ⟨30, 8, (.aggregateInit #[(.inst 15)])⟩,
    ⟨32, 1, (.line 6)⟩,
    ⟨33, 9, (.call (.func "Thread.spawn__anon_99d3205b4060" false (some "atomics.ww")) #[(.agg 11 #[(.int 12 (16777216 : Int)), (.optNull 13)]), (.inst 30)])⟩,
    ⟨39, 14, (.try (.inst 33) #[⟨34, 15, (.errCode (.inst 33))⟩,
    ⟨35, 1, (.line 6)⟩,
    ⟨36, 16, (.bitcast false (.inst 34))⟩,
    ⟨37, 0, (.wrapErr (.inst 36))⟩,
    ⟨38, 17, (.ret (.inst 37))⟩])⟩,
    ⟨40, 18, .alloc⟩,
    ⟨41, 1, (.store (.inst 40) (.inst 39))⟩,
    ⟨42, 19, (.bitcast false (.inst 40))⟩,
    ⟨43, 1, (.dbg (some "h1") (some (.inst 39)))⟩,
    ⟨44, 1, (.line 8)⟩,
    ⟨46, 8, (.aggregateInit #[(.inst 22)])⟩,
    ⟨48, 1, (.line 8)⟩,
    ⟨49, 9, (.call (.func "Thread.spawn__anon_99d3205b4060" false (some "atomics.ww")) #[(.agg 11 #[(.int 12 (16777216 : Int)), (.optNull 13)]), (.inst 46)])⟩,
    ⟨59, 14, (.try (.inst 49) #[⟨50, 15, (.errCode (.inst 49))⟩,
    ⟨51, 1, (.line 7)⟩,
    ⟨52, 14, (.load (.inst 42))⟩,
    ⟨53, 1, (.line 7)⟩,
    ⟨54, 1, (.call (.func "Thread.join" false none) #[(.inst 52)])⟩,
    ⟨55, 1, (.line 8)⟩,
    ⟨56, 16, (.bitcast false (.inst 50))⟩,
    ⟨57, 0, (.wrapErr (.inst 56))⟩,
    ⟨58, 17, (.ret (.inst 57))⟩])⟩,
    ⟨60, 18, .alloc⟩,
    ⟨61, 1, (.store (.inst 60) (.inst 59))⟩,
    ⟨62, 19, (.bitcast false (.inst 60))⟩,
    ⟨63, 1, (.dbg (some "h2") (some (.inst 59)))⟩,
    ⟨64, 1, (.line 9)⟩,
    ⟨65, 14, (.load (.inst 42))⟩,
    ⟨66, 1, (.line 9)⟩,
    ⟨67, 1, (.call (.func "Thread.join" false none) #[(.inst 65)])⟩,
    ⟨68, 1, (.line 10)⟩,
    ⟨69, 14, (.load (.inst 62))⟩,
    ⟨70, 1, (.line 10)⟩,
    ⟨71, 1, (.call (.func "Thread.join" false none) #[(.inst 69)])⟩,
    ⟨72, 1, (.line 11)⟩,
    ⟨73, 21, (.bitcast false (.inst 1))⟩,
    ⟨74, 1, (.line 11)⟩,
    ⟨75, 5, (.block #[⟨76, 1, (.dbg (some "self") (some (.inst 73)))⟩,
    ⟨77, 1, (.dbg (some "order") (some (.enumTag 22 (5 : Int))))⟩,
    ⟨78, 23, .alloc⟩,
    ⟨79, 1, (.store (.inst 78) (.inst 73))⟩,
    ⟨80, 24, (.bitcast false (.inst 78))⟩,
    ⟨81, 1, (.line 2)⟩,
    ⟨82, 21, (.load (.inst 80))⟩,
    ⟨83, 25, (.fieldPtr (.inst 82) 0)⟩,
    ⟨84, 5, (.atomicLoad (.inst 83) .seqCst)⟩,
    ⟨85, 1, (.line 2)⟩,
    ⟨86, 17, (.br 75 (.inst 84))⟩])⟩,
    ⟨87, 1, (.line 11)⟩,
    ⟨88, 5, (.arith .mul .checked (.int 5 (10 : Int)) (.inst 75))⟩,
    ⟨89, 1, (.line 11)⟩,
    ⟨90, 21, (.bitcast false (.inst 8))⟩,
    ⟨91, 1, (.line 11)⟩,
    ⟨92, 5, (.block #[⟨93, 1, (.dbg (some "self") (some (.inst 90)))⟩,
    ⟨94, 1, (.dbg (some "order") (some (.enumTag 22 (5 : Int))))⟩,
    ⟨95, 23, .alloc⟩,
    ⟨96, 1, (.store (.inst 95) (.inst 90))⟩,
    ⟨97, 24, (.bitcast false (.inst 95))⟩,
    ⟨98, 1, (.line 2)⟩,
    ⟨99, 21, (.load (.inst 97))⟩,
    ⟨100, 25, (.fieldPtr (.inst 99) 0)⟩,
    ⟨101, 5, (.atomicLoad (.inst 100) .seqCst)⟩,
    ⟨102, 1, (.line 2)⟩,
    ⟨103, 17, (.br 92 (.inst 101))⟩])⟩,
    ⟨104, 1, (.line 11)⟩,
    ⟨105, 5, (.arith .add .checked (.inst 88) (.inst 92))⟩,
    ⟨106, 1, (.line 11)⟩,
    ⟨107, 0, (.wrapErrPayload (.inst 105))⟩,
    ⟨108, 17, (.ret (.inst 107))⟩] }

/-- `atomics.ww` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_10 : Func :=
  { source_10 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 2, .alloc⟩,
    ⟨2, 1, (.store (.inst 1) (.inst 0))⟩,
    ⟨3, 3, (.bitcast false (.inst 1))⟩,
    ⟨4, 1, (.line 2)⟩,
    ⟨5, 0, (.load (.inst 3))⟩,
    ⟨6, 4, (.fieldPtr (.inst 5) 0)⟩,
    ⟨7, 1, (.line 2)⟩,
    ⟨8, 5, (.load (.inst 6))⟩,
    ⟨9, 1, (.line 2)⟩,
    ⟨10, 1, (.block #[⟨11, 1, (.dbg (some "self") (some (.inst 8)))⟩,
    ⟨12, 1, (.dbg (some "value") (some (.int 6 (1 : Int))))⟩,
    ⟨13, 1, (.dbg (some "order") (some (.enumTag 7 (1 : Int))))⟩,
    ⟨14, 4, .alloc⟩,
    ⟨15, 1, (.store (.inst 14) (.inst 8))⟩,
    ⟨16, 8, (.bitcast false (.inst 14))⟩,
    ⟨17, 1, (.line 2)⟩,
    ⟨18, 5, (.load (.inst 16))⟩,
    ⟨19, 9, (.fieldPtr (.inst 18) 0)⟩,
    ⟨20, 1, (.atomicStore (.inst 19) (.int 6 (1 : Int)) .monotonic)⟩,
    ⟨21, 10, (.br 10 .void)⟩])⟩,
    ⟨22, 1, (.line 3)⟩,
    ⟨23, 0, (.load (.inst 3))⟩,
    ⟨24, 4, (.fieldPtr (.inst 23) 1)⟩,
    ⟨25, 1, (.line 3)⟩,
    ⟨26, 5, (.load (.inst 24))⟩,
    ⟨27, 1, (.line 3)⟩,
    ⟨28, 1, (.block #[⟨29, 1, (.dbg (some "self") (some (.inst 26)))⟩,
    ⟨30, 1, (.dbg (some "value") (some (.int 6 (2 : Int))))⟩,
    ⟨31, 1, (.dbg (some "order") (some (.enumTag 7 (1 : Int))))⟩,
    ⟨32, 4, .alloc⟩,
    ⟨33, 1, (.store (.inst 32) (.inst 26))⟩,
    ⟨34, 8, (.bitcast false (.inst 32))⟩,
    ⟨35, 1, (.line 2)⟩,
    ⟨36, 5, (.load (.inst 34))⟩,
    ⟨37, 9, (.fieldPtr (.inst 36) 0)⟩,
    ⟨38, 1, (.atomicStore (.inst 37) (.int 6 (2 : Int)) .monotonic)⟩,
    ⟨39, 10, (.br 28 .void)⟩])⟩,
    ⟨40, 10, (.ret .void)⟩] }

/-- The exported program. -/
def rawProgram : Program := { program with funcs := #[raw_0, raw_1, raw_2, raw_3, raw_4, raw_5, raw_6, raw_7, raw_8, raw_9, raw_10] }

instance : Models rawProgram := .empty rfl

/-- The two programs differ in the bodies of their functions only. -/
theorem rawShells : program.funcs.toList.map shell = rawProgram.funcs.toList.map shell := rfl

theorem rawAlike : Alike rawProgram program :=
  .of_shells rawShells rfl (.inl rfl)

/-- The steps from `raw_0` to `source_0`. -/
def rawSteps_0 : List Step := [(.rename (.node (.node (.node .nil 0 0 .nil) 1 5 (.node .nil 2 1 .nil)) 3 2 (.node (.node .nil 4 3 .nil) 5 6 (.node .nil 6 4 .nil))) (.node (.node (.node .nil 0 0 .nil) 1 2 (.node .nil 2 3 .nil)) 3 4 (.node (.node .nil 4 6 .nil) 5 1 (.node .nil 6 5 .nil))) 7)]

/-- The steps from `raw_1` to `source_1`. -/
def rawSteps_1 : List Step := [(.copies [30, 31, 32, 42, 43, 44, 46, 58]), (.rename (.node (.node (.node (.node (.node .nil 0 31 (.node .nil 1 0 .nil)) 2 1 (.node .nil 3 32 (.node .nil 4 33 .nil))) 5 2 (.node (.node .nil 6 34 (.node .nil 7 3 .nil)) 8 4 (.node (.node .nil 10 35 .nil) 11 36 (.node .nil 12 5 .nil)))) 13 6 (.node (.node (.node .nil 14 7 (.node .nil 15 8 .nil)) 16 9 (.node (.node .nil 17 37 .nil) 18 38 (.node .nil 20 10 .nil))) 22 39 (.node (.node .nil 23 11 (.node .nil 24 13 .nil)) 25 40 (.node (.node .nil 26 14 .nil) 27 15 (.node .nil 28 16 .nil))))) 29 12 (.node (.node (.node (.node .nil 33 41 (.node .nil 34 42 .nil)) 35 17 (.node .nil 36 43 (.node .nil 37 18 .nil))) 38 44 (.node (.node .nil 39 19 (.node .nil 40 45 .nil)) 41 46 (.node (.node .nil 45 47 .nil) 47 20 (.node .nil 48 21 .nil)))) 49 48 (.node (.node (.node .nil 50 22 (.node .nil 51 23 .nil)) 52 25 (.node (.node .nil 53 26 .nil) 54 27 (.node .nil 55 24 .nil))) 56 49 (.node (.node .nil 57 50 (.node .nil 59 51 .nil)) 60 28 (.node (.node .nil 61 52 .nil) 62 29 (.node .nil 63 30 .nil)))))) (.node (.node (.node (.node (.node .nil 0 1 (.node .nil 1 2 .nil)) 2 5 (.node .nil 3 7 (.node .nil 4 8 .nil))) 5 12 (.node (.node .nil 6 13 (.node .nil 7 14 .nil)) 8 15 (.node (.node .nil 9 16 .nil) 10 20 (.node .nil 11 23 .nil)))) 12 29 (.node (.node (.node .nil 13 24 (.node .nil 14 26 .nil)) 15 27 (.node (.node .nil 16 28 .nil) 17 35 (.node .nil 18 37 .nil))) 19 39 (.node (.node .nil 20 47 (.node .nil 21 48 .nil)) 22 50 (.node (.node .nil 23 51 .nil) 24 55 (.node .nil 25 52 .nil))))) 26 53 (.node (.node (.node (.node .nil 27 54 (.node .nil 28 60 .nil)) 29 62 (.node .nil 30 63 (.node .nil 31 0 .nil))) 32 3 (.node (.node .nil 33 4 (.node .nil 34 6 .nil)) 35 10 (.node (.node .nil 36 11 .nil) 37 17 (.node .nil 38 18 .nil)))) 39 22 (.node (.node (.node .nil 40 25 (.node .nil 41 33 .nil)) 42 34 (.node (.node .nil 43 36 .nil) 44 38 (.node .nil 45 40 .nil))) 46 41 (.node (.node .nil 47 45 (.node .nil 48 49 .nil)) 49 56 (.node (.node .nil 50 57 .nil) 51 59 (.node .nil 52 61 .nil)))))) 53)]

/-- The steps from `raw_2` to `source_2`. -/
def rawSteps_2 : List Step := [(.copies [30, 31, 32, 42, 43, 44, 46, 58]), (.rename (.node (.node (.node (.node (.node .nil 0 31 (.node .nil 1 0 .nil)) 2 1 (.node .nil 3 32 (.node .nil 4 33 .nil))) 5 2 (.node (.node .nil 6 34 (.node .nil 7 3 .nil)) 8 4 (.node (.node .nil 10 35 .nil) 11 36 (.node .nil 12 5 .nil)))) 13 6 (.node (.node (.node .nil 14 7 (.node .nil 15 8 .nil)) 16 9 (.node (.node .nil 17 37 .nil) 18 38 (.node .nil 20 10 .nil))) 22 39 (.node (.node .nil 23 11 (.node .nil 24 13 .nil)) 25 40 (.node (.node .nil 26 14 .nil) 27 15 (.node .nil 28 16 .nil))))) 29 12 (.node (.node (.node (.node .nil 33 41 (.node .nil 34 42 .nil)) 35 17 (.node .nil 36 43 (.node .nil 37 18 .nil))) 38 44 (.node (.node .nil 39 19 (.node .nil 40 45 .nil)) 41 46 (.node (.node .nil 45 47 .nil) 47 20 (.node .nil 48 21 .nil)))) 49 48 (.node (.node (.node .nil 50 22 (.node .nil 51 23 .nil)) 52 25 (.node (.node .nil 53 26 .nil) 54 27 (.node .nil 55 24 .nil))) 56 49 (.node (.node .nil 57 50 (.node .nil 59 51 .nil)) 60 28 (.node (.node .nil 61 52 .nil) 62 29 (.node .nil 63 30 .nil)))))) (.node (.node (.node (.node (.node .nil 0 1 (.node .nil 1 2 .nil)) 2 5 (.node .nil 3 7 (.node .nil 4 8 .nil))) 5 12 (.node (.node .nil 6 13 (.node .nil 7 14 .nil)) 8 15 (.node (.node .nil 9 16 .nil) 10 20 (.node .nil 11 23 .nil)))) 12 29 (.node (.node (.node .nil 13 24 (.node .nil 14 26 .nil)) 15 27 (.node (.node .nil 16 28 .nil) 17 35 (.node .nil 18 37 .nil))) 19 39 (.node (.node .nil 20 47 (.node .nil 21 48 .nil)) 22 50 (.node (.node .nil 23 51 .nil) 24 55 (.node .nil 25 52 .nil))))) 26 53 (.node (.node (.node (.node .nil 27 54 (.node .nil 28 60 .nil)) 29 62 (.node .nil 30 63 (.node .nil 31 0 .nil))) 32 3 (.node (.node .nil 33 4 (.node .nil 34 6 .nil)) 35 10 (.node (.node .nil 36 11 .nil) 37 17 (.node .nil 38 18 .nil)))) 39 22 (.node (.node (.node .nil 40 25 (.node .nil 41 33 .nil)) 42 34 (.node (.node .nil 43 36 .nil) 44 38 (.node .nil 45 40 .nil))) 46 41 (.node (.node .nil 47 45 (.node .nil 48 49 .nil)) 49 56 (.node (.node .nil 50 57 .nil) 51 59 (.node .nil 52 61 .nil)))))) 53)]

/-- The steps from `raw_3` to `source_3`. -/
def rawSteps_3 : List Step := [(.copies [1, 2, 3, 5, 10, 19, 20, 21, 23]), (.rename (.node (.node (.node (.node .nil 0 0 .nil) 4 11 (.node .nil 6 1 (.node .nil 7 2 .nil))) 8 3 (.node (.node .nil 9 12 .nil) 11 4 (.node .nil 12 13 (.node .nil 13 5 .nil)))) 14 14 (.node (.node (.node .nil 15 6 .nil) 16 15 (.node .nil 17 16 (.node .nil 18 17 .nil))) 22 18 (.node (.node .nil 24 7 .nil) 25 8 (.node .nil 26 9 (.node .nil 27 10 .nil))))) (.node (.node (.node (.node .nil 0 0 .nil) 1 6 (.node .nil 2 7 (.node .nil 3 8 .nil))) 4 11 (.node (.node .nil 5 13 .nil) 6 15 (.node .nil 7 24 (.node .nil 8 25 .nil)))) 9 26 (.node (.node (.node .nil 10 27 .nil) 11 4 (.node .nil 12 9 (.node .nil 13 12 .nil))) 14 14 (.node (.node .nil 15 16 .nil) 16 17 (.node .nil 17 18 (.node .nil 18 22 .nil))))) 19)]

/-- The steps from `raw_4` to `source_4`. -/
def rawSteps_4 : List Step := [(.copies [1, 2, 3, 5, 10, 19, 20, 21, 23]), (.rename (.node (.node (.node (.node .nil 0 0 .nil) 4 11 (.node .nil 6 1 (.node .nil 7 2 .nil))) 8 3 (.node (.node .nil 9 12 .nil) 11 4 (.node .nil 12 13 (.node .nil 13 5 .nil)))) 14 14 (.node (.node (.node .nil 15 6 .nil) 16 15 (.node .nil 17 16 (.node .nil 18 17 .nil))) 22 18 (.node (.node .nil 24 7 .nil) 25 8 (.node .nil 26 9 (.node .nil 27 10 .nil))))) (.node (.node (.node (.node .nil 0 0 .nil) 1 6 (.node .nil 2 7 (.node .nil 3 8 .nil))) 4 11 (.node (.node .nil 5 13 .nil) 6 15 (.node .nil 7 24 (.node .nil 8 25 .nil)))) 9 26 (.node (.node (.node .nil 10 27 .nil) 11 4 (.node .nil 12 9 (.node .nil 13 12 .nil))) 14 14 (.node (.node .nil 15 16 .nil) 16 17 (.node .nil 17 18 (.node .nil 18 22 .nil))))) 19)]

/-- The steps from `raw_5` to `source_5`. -/
def rawSteps_5 : List Step := [(.copies [1, 2, 3, 7, 18, 19, 20, 22, 36, 42, 59, 67, 77, 78, 79, 81]), (.rename (.node (.node (.node (.node (.node (.node .nil 0 0 .nil) 4 47 (.node .nil 5 1 .nil)) 6 48 (.node (.node .nil 8 2 .nil) 9 49 (.node .nil 10 3 (.node .nil 11 4 .nil)))) 12 50 (.node (.node (.node .nil 13 5 .nil) 14 51 (.node .nil 15 6 (.node .nil 16 52 .nil))) 17 53 (.node (.node .nil 21 54 .nil) 23 7 (.node .nil 24 8 (.node .nil 25 55 .nil))))) 26 9 (.node (.node (.node (.node .nil 27 10 .nil) 29 56 (.node .nil 30 11 (.node .nil 31 12 .nil))) 33 57 (.node (.node .nil 35 58 .nil) 37 13 (.node .nil 38 59 (.node .nil 39 14 .nil)))) 40 15 (.node (.node (.node .nil 41 60 .nil) 43 16 (.node .nil 44 17 (.node .nil 45 61 .nil))) 46 18 (.node (.node .nil 47 19 .nil) 48 23 (.node .nil 49 24 (.node .nil 50 20 .nil)))))) 51 21 (.node (.node (.node (.node (.node .nil 52 22 .nil) 53 25 (.node .nil 54 26 .nil)) 55 27 (.node (.node .nil 56 62 .nil) 57 28 (.node .nil 58 63 (.node .nil 60 29 .nil)))) 61 64 (.node (.node (.node .nil 62 30 .nil) 63 31 (.node .nil 64 65 (.node .nil 65 32 .nil))) 66 66 (.node (.node .nil 68 33 .nil) 69 34 (.node .nil 70 67 (.node .nil 71 35 .nil))))) 72 68 (.node (.node (.node (.node .nil 73 69 .nil) 74 70 (.node .nil 75 71 (.node .nil 76 72 .nil))) 80 73 (.node (.node .nil 82 36 .nil) 83 37 (.node .nil 84 74 (.node .nil 85 38 .nil)))) 86 39 (.node (.node (.node .nil 87 41 .nil) 88 42 (.node .nil 89 43 (.node .nil 90 40 .nil))) 91 44 (.node (.node .nil 92 75 .nil) 93 76 (.node .nil 96 45 (.node .nil 97 46 .nil))))))) (.node (.node (.node (.node (.node (.node .nil 0 0 .nil) 1 5 (.node .nil 2 8 .nil)) 3 10 (.node (.node .nil 4 11 .nil) 5 13 (.node .nil 6 15 (.node .nil 7 23 .nil)))) 8 24 (.node (.node (.node .nil 9 26 .nil) 10 27 (.node .nil 11 30 (.node .nil 12 31 .nil))) 13 37 (.node (.node .nil 14 39 .nil) 15 40 (.node .nil 16 43 (.node .nil 17 44 .nil))))) 18 46 (.node (.node (.node (.node .nil 19 47 .nil) 20 50 (.node .nil 21 51 (.node .nil 22 52 .nil))) 23 48 (.node (.node .nil 24 49 .nil) 25 53 (.node .nil 26 54 (.node .nil 27 55 .nil)))) 28 57 (.node (.node (.node .nil 29 60 .nil) 30 62 (.node .nil 31 63 (.node .nil 32 65 .nil))) 33 68 (.node (.node .nil 34 69 .nil) 35 71 (.node .nil 36 82 (.node .nil 37 83 .nil)))))) 38 85 (.node (.node (.node (.node (.node .nil 39 86 .nil) 40 90 (.node .nil 41 87 .nil)) 42 88 (.node (.node .nil 43 89 .nil) 44 91 (.node .nil 45 96 (.node .nil 46 97 .nil)))) 47 4 (.node (.node (.node .nil 48 6 .nil) 49 9 (.node .nil 50 12 (.node .nil 51 14 .nil))) 52 16 (.node (.node .nil 53 17 .nil) 54 21 (.node .nil 55 25 (.node .nil 56 29 .nil))))) 57 33 (.node (.node (.node (.node .nil 58 35 .nil) 59 38 (.node .nil 60 41 (.node .nil 61 45 .nil))) 62 56 (.node (.node .nil 63 58 .nil) 64 61 (.node .nil 65 64 (.node .nil 66 66 .nil)))) 67 70 (.node (.node (.node .nil 68 72 .nil) 69 73 (.node .nil 70 74 (.node .nil 71 75 .nil))) 72 76 (.node (.node .nil 73 80 .nil) 74 84 (.node .nil 75 92 (.node .nil 76 93 .nil))))))) 77)]

/-- The steps from `raw_6` to `source_6`. -/
def rawSteps_6 : List Step := [(.copies [1, 2, 3, 5, 14, 15, 16, 18, 23, 27, 36, 37, 38, 40]), (.rename (.node (.node (.node (.node (.node .nil 0 0 .nil) 4 18 (.node .nil 6 1 .nil)) 7 19 (.node (.node .nil 8 2 .nil) 9 20 (.node .nil 10 3 .nil))) 11 21 (.node (.node (.node .nil 12 22 .nil) 13 23 (.node .nil 17 24 .nil)) 19 4 (.node (.node .nil 20 5 .nil) 21 6 (.node .nil 22 25 (.node .nil 24 7 .nil))))) 25 8 (.node (.node (.node (.node .nil 26 26 .nil) 28 9 (.node .nil 29 27 .nil)) 30 10 (.node (.node .nil 31 11 .nil) 32 28 (.node .nil 33 12 .nil))) 34 29 (.node (.node (.node .nil 35 30 .nil) 39 31 (.node .nil 41 13 .nil)) 42 14 (.node (.node .nil 43 32 .nil) 44 15 (.node .nil 45 16 (.node .nil 46 17 .nil)))))) (.node (.node (.node (.node (.node .nil 0 0 .nil) 1 6 (.node .nil 2 8 .nil)) 3 10 (.node (.node .nil 4 19 .nil) 5 20 (.node .nil 6 21 .nil))) 7 24 (.node (.node (.node .nil 8 25 .nil) 9 28 (.node .nil 10 30 .nil)) 11 31 (.node (.node .nil 12 33 .nil) 13 41 (.node .nil 14 42 (.node .nil 15 44 .nil))))) 16 45 (.node (.node (.node (.node .nil 17 46 .nil) 18 4 (.node .nil 19 7 .nil)) 20 9 (.node (.node .nil 21 11 .nil) 22 12 (.node .nil 23 13 .nil))) 24 17 (.node (.node (.node .nil 25 22 .nil) 26 26 (.node .nil 27 29 .nil)) 28 32 (.node (.node .nil 29 34 .nil) 30 35 (.node .nil 31 39 (.node .nil 32 43 .nil)))))) 33)]

/-- The steps from `raw_7` to `source_7`. -/
def rawSteps_7 : List Step := [(.copies [52, 53, 54, 64, 72, 73, 74, 77, 81]), (.rename (.node (.node (.node (.node (.node (.node .nil 0 47 .nil) 1 0 (.node .nil 2 48 .nil)) 3 1 (.node (.node .nil 4 2 .nil) 6 49 (.node .nil 7 50 (.node .nil 8 3 .nil)))) 9 51 (.node (.node (.node .nil 10 4 .nil) 11 5 (.node .nil 13 52 (.node .nil 14 53 .nil))) 15 6 (.node (.node .nil 16 7 .nil) 17 54 (.node .nil 18 55 (.node .nil 19 8 .nil))))) 20 9 (.node (.node (.node (.node .nil 21 56 .nil) 22 57 (.node .nil 23 10 (.node .nil 24 11 .nil))) 25 12 (.node (.node .nil 26 13 .nil) 27 14 (.node .nil 28 15 (.node .nil 29 16 .nil)))) 30 58 (.node (.node (.node .nil 31 59 .nil) 32 17 (.node .nil 33 18 (.node .nil 34 19 .nil))) 35 20 (.node (.node .nil 36 21 .nil) 37 22 (.node .nil 38 23 (.node .nil 39 60 .nil)))))) 40 61 (.node (.node (.node (.node (.node .nil 42 24 .nil) 44 62 (.node .nil 45 25 (.node .nil 46 27 .nil))) 47 63 (.node (.node .nil 48 28 .nil) 49 29 (.node .nil 50 30 (.node .nil 51 26 .nil)))) 55 64 (.node (.node (.node .nil 56 65 .nil) 58 31 (.node .nil 60 66 (.node .nil 61 32 .nil))) 62 34 (.node (.node .nil 63 67 .nil) 65 68 (.node .nil 66 35 (.node .nil 67 69 .nil))))) 68 36 (.node (.node (.node (.node .nil 69 37 .nil) 70 38 (.node .nil 71 33 (.node .nil 75 70 .nil))) 76 71 (.node (.node .nil 78 72 .nil) 79 39 (.node .nil 80 73 (.node .nil 82 74 .nil)))) 83 40 (.node (.node (.node .nil 84 75 .nil) 85 41 (.node .nil 86 42 (.node .nil 87 76 .nil))) 88 43 (.node (.node .nil 89 44 .nil) 90 77 (.node .nil 91 45 (.node .nil 92 46 .nil))))))) (.node (.node (.node (.node (.node (.node .nil 0 1 .nil) 1 3 (.node .nil 2 4 .nil)) 3 8 (.node (.node .nil 4 10 .nil) 5 11 (.node .nil 6 15 (.node .nil 7 16 .nil)))) 8 19 (.node (.node (.node .nil 9 20 .nil) 10 23 (.node .nil 11 24 (.node .nil 12 25 .nil))) 13 26 (.node (.node .nil 14 27 .nil) 15 28 (.node .nil 16 29 (.node .nil 17 32 .nil))))) 18 33 (.node (.node (.node (.node .nil 19 34 .nil) 20 35 (.node .nil 21 36 (.node .nil 22 37 .nil))) 23 38 (.node (.node .nil 24 42 .nil) 25 45 (.node .nil 26 51 (.node .nil 27 46 .nil)))) 28 48 (.node (.node (.node .nil 29 49 .nil) 30 50 (.node .nil 31 58 (.node .nil 32 61 .nil))) 33 71 (.node (.node .nil 34 62 .nil) 35 66 (.node .nil 36 68 (.node .nil 37 69 .nil)))))) 38 70 (.node (.node (.node (.node (.node .nil 39 79 .nil) 40 83 (.node .nil 41 85 (.node .nil 42 86 .nil))) 43 88 (.node (.node .nil 44 89 .nil) 45 91 (.node .nil 46 92 (.node .nil 47 0 .nil)))) 48 2 (.node (.node (.node .nil 49 6 .nil) 50 7 (.node .nil 51 9 (.node .nil 52 13 .nil))) 53 14 (.node (.node .nil 54 17 .nil) 55 18 (.node .nil 56 21 (.node .nil 57 22 .nil))))) 58 30 (.node (.node (.node (.node .nil 59 31 .nil) 60 39 (.node .nil 61 40 (.node .nil 62 44 .nil))) 63 47 (.node (.node .nil 64 55 .nil) 65 56 (.node .nil 66 60 (.node .nil 67 63 .nil)))) 68 65 (.node (.node (.node .nil 69 67 .nil) 70 75 (.node .nil 71 76 (.node .nil 72 78 .nil))) 73 80 (.node (.node .nil 74 82 .nil) 75 84 (.node .nil 76 87 (.node .nil 77 90 .nil))))))) 78)]

/-- The steps from `raw_8` to `source_8`. -/
def rawSteps_8 : List Step := [(.copies [40, 41, 42, 52, 60, 61, 62, 65, 69, 80, 81, 82, 84]), (.drop [] [(102, .pair false), (120, .pair false), (130, .pair false)] (.node (.node (.node (.node (.node (.node .nil 0 1 (.node .nil 1 2 .nil)) 2 3 (.node (.node .nil 3 1 .nil) 4 4 (.node .nil 5 1 .nil))) 6 7 (.node (.node (.node .nil 7 8 .nil) 8 1 (.node .nil 9 8 .nil)) 10 1 (.node (.node .nil 11 8 .nil) 12 1 (.node .nil 13 1 .nil)))) 14 1 (.node (.node (.node .nil 15 10 (.node .nil 16 11 .nil)) 17 1 (.node (.node .nil 18 8 .nil) 19 1 (.node .nil 20 1 .nil))) 21 1 (.node (.node (.node .nil 22 10 .nil) 23 11 (.node .nil 24 1 .nil)) 25 8 (.node (.node .nil 26 1 .nil) 27 1 (.node .nil 28 1 .nil))))) 30 12 (.node (.node (.node (.node .nil 32 1 (.node .nil 33 13 .nil)) 34 18 (.node (.node .nil 35 1 .nil) 36 19 (.node .nil 37 0 .nil))) 38 20 (.node (.node (.node .nil 39 17 .nil) 43 1 (.node .nil 44 1 .nil)) 46 12 (.node (.node .nil 48 1 .nil) 49 13 (.node .nil 50 18 .nil)))) 51 1 (.node (.node (.node .nil 53 1 (.node .nil 54 1 .nil)) 55 1 (.node (.node .nil 56 19 .nil) 57 0 (.node .nil 58 20 .nil))) 59 17 (.node (.node (.node .nil 63 1 .nil) 64 1 (.node .nil 66 1 .nil)) 67 1 (.node (.node .nil 68 1 .nil) 70 1 (.node .nil 71 1 .nil)))))) 72 1 (.node (.node (.node (.node (.node .nil 73 3 (.node .nil 74 1 .nil)) 75 24 (.node (.node .nil 76 1 .nil) 77 6 (.node .nil 78 1 .nil))) 79 1 (.node (.node (.node .nil 83 1 .nil) 85 28 (.node .nil 86 6 .nil)) 87 1 (.node (.node .nil 88 20 .nil) 89 1 (.node .nil 90 1 .nil)))) 91 6 (.node (.node (.node .nil 92 1 (.node .nil 93 7 .nil)) 94 1 (.node (.node .nil 95 9 .nil) 96 29 (.node .nil 97 20 .nil))) 98 20 (.node (.node (.node .nil 99 1 .nil) 100 20 (.node .nil 101 20 .nil)) 102 8 (.node (.node .nil 103 6 .nil) 104 1 (.node .nil 105 6 .nil))))) 106 1 (.node (.node (.node (.node .nil 107 6 (.node .nil 108 1 .nil)) 109 7 (.node (.node .nil 110 1 .nil) 111 7 (.node .nil 112 1 .nil))) 113 9 (.node (.node (.node .nil 114 29 .nil) 115 20 (.node .nil 116 20 .nil)) 117 1 (.node (.node .nil 118 20 .nil) 119 20 (.node .nil 120 8 .nil)))) 121 6 (.node (.node (.node (.node .nil 122 1 .nil) 123 9 (.node .nil 124 29 .nil)) 125 20 (.node (.node .nil 126 20 .nil) 127 1 (.node .nil 128 20 .nil))) 129 20 (.node (.node (.node .nil 130 8 .nil) 131 6 (.node .nil 132 1 .nil)) 133 6 (.node (.node .nil 134 1 .nil) 135 0 (.node .nil 136 20 .nil)))))))), (.rename (.node (.node (.node (.node (.node (.node .nil 0 77 (.node .nil 1 0 .nil)) 2 1 (.node (.node .nil 3 78 .nil) 4 2 (.node .nil 5 3 .nil))) 6 4 (.node (.node .nil 7 5 (.node .nil 8 6 .nil)) 9 7 (.node (.node .nil 10 8 .nil) 11 9 (.node .nil 12 10 .nil)))) 13 79 (.node (.node (.node .nil 14 80 (.node .nil 15 11 .nil)) 16 12 (.node (.node .nil 17 13 .nil) 18 14 (.node .nil 19 15 .nil))) 20 81 (.node (.node (.node .nil 21 82 .nil) 22 16 (.node .nil 23 17 .nil)) 24 18 (.node (.node .nil 25 19 .nil) 26 20 (.node .nil 27 83 .nil))))) 28 84 (.node (.node (.node (.node .nil 30 21 (.node .nil 32 85 .nil)) 33 22 (.node (.node .nil 34 24 .nil) 35 86 (.node .nil 36 25 .nil))) 37 26 (.node (.node (.node .nil 38 27 .nil) 39 23 (.node .nil 43 87 .nil)) 44 88 (.node (.node .nil 46 28 .nil) 48 89 (.node .nil 49 29 .nil)))) 50 31 (.node (.node (.node .nil 51 90 (.node .nil 53 91 .nil)) 54 32 (.node (.node .nil 55 92 .nil) 56 33 (.node .nil 57 34 .nil))) 58 35 (.node (.node (.node .nil 59 30 .nil) 63 93 (.node .nil 64 94 .nil)) 66 95 (.node (.node .nil 67 36 .nil) 68 96 (.node .nil 70 97 .nil)))))) 71 37 (.node (.node (.node (.node (.node .nil 72 98 (.node .nil 73 38 .nil)) 74 99 (.node (.node .nil 75 39 .nil) 76 100 (.node .nil 77 40 .nil))) 78 101 (.node (.node .nil 79 102 (.node .nil 83 103 .nil)) 85 41 (.node (.node .nil 86 42 .nil) 87 104 (.node .nil 88 43 .nil)))) 89 105 (.node (.node (.node .nil 90 106 (.node .nil 91 44 .nil)) 92 107 (.node (.node .nil 93 45 .nil) 94 108 (.node .nil 95 46 .nil))) 96 47 (.node (.node (.node .nil 97 51 .nil) 98 52 (.node .nil 99 48 .nil)) 100 49 (.node (.node .nil 101 50 .nil) 103 53 (.node .nil 104 109 .nil))))) 105 54 (.node (.node (.node (.node .nil 106 110 (.node .nil 107 55 .nil)) 108 111 (.node (.node .nil 109 56 .nil) 110 112 (.node .nil 111 57 .nil))) 112 113 (.node (.node (.node .nil 113 58 .nil) 114 59 (.node .nil 115 63 .nil)) 116 64 (.node (.node .nil 117 60 .nil) 118 61 (.node .nil 119 62 .nil)))) 121 65 (.node (.node (.node .nil 122 114 (.node .nil 123 66 .nil)) 124 67 (.node (.node .nil 125 71 .nil) 126 72 (.node .nil 127 68 .nil))) 128 69 (.node (.node (.node .nil 129 70 .nil) 131 73 (.node .nil 132 115 .nil)) 133 74 (.node (.node .nil 134 116 .nil) 135 75 (.node .nil 136 76 .nil))))))) (.node (.node (.node (.node (.node (.node .nil 0 1 (.node .nil 1 2 .nil)) 2 4 (.node (.node .nil 3 5 .nil) 4 6 (.node .nil 5 7 .nil))) 6 8 (.node (.node .nil 7 9 (.node .nil 8 10 .nil)) 9 11 (.node (.node .nil 10 12 .nil) 11 15 (.node .nil 12 16 .nil)))) 13 17 (.node (.node (.node .nil 14 18 (.node .nil 15 19 .nil)) 16 22 (.node (.node .nil 17 23 .nil) 18 24 (.node .nil 19 25 .nil))) 20 26 (.node (.node (.node .nil 21 30 .nil) 22 33 (.node .nil 23 39 .nil)) 24 34 (.node (.node .nil 25 36 .nil) 26 37 (.node .nil 27 38 .nil))))) 28 46 (.node (.node (.node (.node .nil 29 49 (.node .nil 30 59 .nil)) 31 50 (.node (.node .nil 32 54 .nil) 33 56 (.node .nil 34 57 .nil))) 35 58 (.node (.node (.node .nil 36 67 .nil) 37 71 (.node .nil 38 73 .nil)) 39 75 (.node (.node .nil 40 77 .nil) 41 85 (.node .nil 42 86 .nil)))) 43 88 (.node (.node (.node .nil 44 91 (.node .nil 45 93 .nil)) 46 95 (.node (.node .nil 47 96 .nil) 48 99 (.node .nil 49 100 .nil))) 50 101 (.node (.node (.node .nil 51 97 .nil) 52 98 (.node .nil 53 103 .nil)) 54 105 (.node (.node .nil 55 107 .nil) 56 109 (.node .nil 57 111 .nil)))))) 58 113 (.node (.node (.node (.node (.node .nil 59 114 (.node .nil 60 117 .nil)) 61 118 (.node (.node .nil 62 119 .nil) 63 115 (.node .nil 64 116 .nil))) 65 121 (.node (.node .nil 66 123 (.node .nil 67 124 .nil)) 68 127 (.node (.node .nil 69 128 .nil) 70 129 (.node .nil 71 125 .nil)))) 72 126 (.node (.node (.node .nil 73 131 (.node .nil 74 133 .nil)) 75 135 (.node (.node .nil 76 136 .nil) 77 0 (.node .nil 78 3 .nil))) 79 13 (.node (.node (.node .nil 80 14 .nil) 81 20 (.node .nil 82 21 .nil)) 83 27 (.node (.node .nil 84 28 .nil) 85 32 (.node .nil 86 35 .nil))))) 87 43 (.node (.node (.node (.node .nil 88 44 (.node .nil 89 48 .nil)) 90 51 (.node (.node .nil 91 53 .nil) 92 55 (.node .nil 93 63 .nil))) 94 64 (.node (.node (.node .nil 95 66 .nil) 96 68 (.node .nil 97 70 .nil)) 98 72 (.node (.node .nil 99 74 .nil) 100 76 (.node .nil 101 78 .nil)))) 102 79 (.node (.node (.node .nil 103 83 (.node .nil 104 87 .nil)) 105 89 (.node (.node .nil 106 90 .nil) 107 92 (.node .nil 108 94 .nil))) 109 104 (.node (.node (.node .nil 110 106 .nil) 111 108 (.node .nil 112 110 .nil)) 113 112 (.node (.node .nil 114 122 .nil) 115 132 (.node .nil 116 134 .nil))))))) 117)]

/-- The steps from `raw_9` to `source_9`. -/
def rawSteps_9 : List Step := [(.copies [40, 41, 42, 52, 60, 61, 62, 65, 69, 78, 79, 80, 82, 95, 96, 97, 99]), (.rename (.node (.node (.node (.node (.node (.node .nil 0 47 .nil) 1 0 (.node .nil 2 48 (.node .nil 3 1 .nil))) 4 2 (.node (.node .nil 6 49 .nil) 7 50 (.node .nil 8 3 (.node .nil 9 51 .nil)))) 10 4 (.node (.node (.node .nil 11 5 .nil) 13 52 (.node .nil 14 53 (.node .nil 15 6 .nil))) 16 7 (.node (.node .nil 17 8 (.node .nil 18 9 .nil)) 19 10 (.node .nil 20 54 (.node .nil 21 55 .nil))))) 22 11 (.node (.node (.node (.node .nil 23 12 .nil) 24 13 (.node .nil 25 14 (.node .nil 26 15 .nil))) 27 56 (.node (.node .nil 28 57 (.node .nil 30 16 .nil)) 32 58 (.node .nil 33 17 (.node .nil 34 19 .nil)))) 35 59 (.node (.node (.node .nil 36 20 .nil) 37 21 (.node .nil 38 22 (.node .nil 39 18 .nil))) 43 60 (.node (.node .nil 44 61 (.node .nil 46 23 .nil)) 48 62 (.node .nil 49 24 (.node .nil 50 26 .nil)))))) 51 63 (.node (.node (.node (.node (.node .nil 53 64 .nil) 54 27 (.node .nil 55 65 (.node .nil 56 28 .nil))) 57 29 (.node (.node .nil 58 30 (.node .nil 59 25 .nil)) 63 66 (.node .nil 64 67 (.node .nil 66 68 .nil)))) 67 31 (.node (.node (.node .nil 68 69 .nil) 70 70 (.node .nil 71 32 (.node .nil 72 71 .nil))) 73 33 (.node (.node .nil 74 72 (.node .nil 75 34 .nil)) 76 73 (.node .nil 77 74 (.node .nil 81 75 .nil))))) 83 35 (.node (.node (.node (.node .nil 84 36 .nil) 85 76 (.node .nil 86 37 (.node .nil 87 77 .nil))) 88 38 (.node (.node .nil 89 78 (.node .nil 90 39 .nil)) 91 79 (.node .nil 92 40 (.node .nil 93 80 .nil)))) 94 81 (.node (.node (.node .nil 98 82 .nil) 100 41 (.node .nil 101 42 (.node .nil 102 83 .nil))) 103 43 (.node (.node .nil 104 84 (.node .nil 105 44 .nil)) 106 85 (.node .nil 107 45 (.node .nil 108 46 .nil))))))) (.node (.node (.node (.node (.node (.node .nil 0 1 .nil) 1 3 (.node .nil 2 4 (.node .nil 3 8 .nil))) 4 10 (.node (.node .nil 5 11 .nil) 6 15 (.node .nil 7 16 (.node .nil 8 17 .nil)))) 9 18 (.node (.node (.node .nil 10 19 .nil) 11 22 (.node .nil 12 23 (.node .nil 13 24 .nil))) 14 25 (.node (.node .nil 15 26 (.node .nil 16 30 .nil)) 17 33 (.node .nil 18 39 (.node .nil 19 34 .nil))))) 20 36 (.node (.node (.node (.node .nil 21 37 .nil) 22 38 (.node .nil 23 46 (.node .nil 24 49 .nil))) 25 59 (.node (.node .nil 26 50 (.node .nil 27 54 .nil)) 28 56 (.node .nil 29 57 (.node .nil 30 58 .nil)))) 31 67 (.node (.node (.node .nil 32 71 .nil) 33 73 (.node .nil 34 75 (.node .nil 35 83 .nil))) 36 84 (.node (.node .nil 37 86 (.node .nil 38 88 .nil)) 39 90 (.node .nil 40 92 (.node .nil 41 100 .nil)))))) 42 101 (.node (.node (.node (.node (.node .nil 43 103 .nil) 44 105 (.node .nil 45 107 (.node .nil 46 108 .nil))) 47 0 (.node (.node .nil 48 2 (.node .nil 49 6 .nil)) 50 7 (.node .nil 51 9 (.node .nil 52 13 .nil)))) 53 14 (.node (.node (.node .nil 54 20 .nil) 55 21 (.node .nil 56 27 (.node .nil 57 28 .nil))) 58 32 (.node (.node .nil 59 35 (.node .nil 60 43 .nil)) 61 44 (.node .nil 62 48 (.node .nil 63 51 .nil))))) 64 53 (.node (.node (.node (.node .nil 65 55 .nil) 66 63 (.node .nil 67 64 (.node .nil 68 66 .nil))) 69 68 (.node (.node .nil 70 70 (.node .nil 71 72 .nil)) 72 74 (.node .nil 73 76 (.node .nil 74 77 .nil)))) 75 81 (.node (.node (.node .nil 76 85 .nil) 77 87 (.node .nil 78 89 (.node .nil 79 91 .nil))) 80 93 (.node (.node .nil 81 94 (.node .nil 82 98 .nil)) 83 102 (.node .nil 84 104 (.node .nil 85 106 .nil))))))) 86)]

/-- The steps from `raw_10` to `source_10`. -/
def rawSteps_10 : List Step := [(.copies [1, 2, 3, 5, 14, 15, 16, 18, 23, 32, 33, 34, 36]), (.rename (.node (.node (.node (.node .nil 0 0 (.node .nil 4 14 .nil)) 6 1 (.node (.node .nil 7 15 .nil) 8 2 (.node .nil 9 16 .nil))) 10 3 (.node (.node .nil 11 17 (.node .nil 12 18 .nil)) 13 19 (.node (.node .nil 17 20 .nil) 19 4 (.node .nil 20 5 .nil)))) 21 6 (.node (.node (.node .nil 22 21 (.node .nil 24 7 .nil)) 25 22 (.node (.node .nil 26 8 .nil) 27 23 (.node .nil 28 9 .nil))) 29 24 (.node (.node (.node .nil 30 25 .nil) 31 26 (.node .nil 35 27 .nil)) 37 10 (.node (.node .nil 38 11 .nil) 39 12 (.node .nil 40 13 .nil))))) (.node (.node (.node (.node .nil 0 0 (.node .nil 1 6 .nil)) 2 8 (.node (.node .nil 3 10 .nil) 4 19 (.node .nil 5 20 .nil))) 6 21 (.node (.node .nil 7 24 (.node .nil 8 26 .nil)) 9 28 (.node (.node .nil 10 37 .nil) 11 38 (.node .nil 12 39 .nil)))) 13 40 (.node (.node (.node .nil 14 4 (.node .nil 15 7 .nil)) 16 9 (.node (.node .nil 17 11 .nil) 18 12 (.node .nil 19 13 .nil))) 20 17 (.node (.node (.node .nil 21 22 .nil) 22 25 (.node .nil 23 27 .nil)) 24 29 (.node (.node .nil 25 30 .nil) 26 31 (.node .nil 27 35 .nil))))) 28)]

attribute [local cbv_eval] callee_4

set_option maxHeartbeats 912000 in
set_option cbv.maxSteps 1380000 in
set_option maxRecDepth 10400 in
/-- The steps from exported functions to the canonical ones, evaluated, and the names that each calls. -/
theorem raw_steps_0 :
    Walk.everyBody (callsTo false []) source_0.body.toList = true ∧
    Step.chain .eq rawSteps_0 raw_0 = Step.chain .eq [] source_0 ∧
    Walk.everyBody (callsTo false []) raw_0.body.toList = true ∧
    Step.chain .le rawSteps_1 raw_1 = Step.chain .eq [] source_1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> cbv

set_option maxHeartbeats 1044000 in
set_option cbv.maxSteps 1710000 in
set_option maxRecDepth 12050 in
/-- The steps from exported functions to the canonical ones, evaluated, and the names that each calls. -/
theorem raw_steps_1 :
    Step.chain .le rawSteps_2 raw_2 = Step.chain .eq [] source_2 ∧
    Step.chain .le rawSteps_3 raw_3 = Step.chain .eq [] source_3 := by
  refine ⟨?_, ?_⟩ <;> cbv

set_option maxHeartbeats 588000 in
set_option cbv.maxSteps 570000 in
set_option maxRecDepth 6350 in
/-- The steps from exported functions to the canonical ones, evaluated, and the names that each calls. -/
theorem raw_steps_2 :
    Step.chain .le rawSteps_4 raw_4 = Step.chain .eq [] source_4 := by
  cbv

set_option maxHeartbeats 1080000 in
set_option cbv.maxSteps 1800000 in
set_option maxRecDepth 12500 in
/-- The steps from exported functions to the canonical ones, evaluated, and the names that each calls. -/
theorem raw_steps_3 :
    Step.chain .le rawSteps_5 raw_5 = Step.chain .eq [] source_5 := by
  cbv

set_option maxHeartbeats 720000 in
set_option cbv.maxSteps 900000 in
set_option maxRecDepth 8000 in
/-- The steps from exported functions to the canonical ones, evaluated, and the names that each calls. -/
theorem raw_steps_4 :
    Step.chain .le rawSteps_6 raw_6 = Step.chain .eq [] source_6 := by
  cbv

set_option maxHeartbeats 1060000 in
set_option cbv.maxSteps 1750000 in
set_option maxRecDepth 12250 in
/-- The steps from exported functions to the canonical ones, evaluated, and the names that each calls. -/
theorem raw_steps_5 :
    Step.chain .le rawSteps_7 raw_7 = Step.chain .eq [] source_7 := by
  cbv

set_option maxHeartbeats 1400000 in
set_option cbv.maxSteps 2600000 in
set_option maxRecDepth 16500 in
/-- The steps from exported functions to the canonical ones, evaluated, and the names that each calls. -/
theorem raw_steps_6 :
    Step.chain .ub rawSteps_8 raw_8 = Step.chain .eq [] source_8 := by
  cbv

set_option maxHeartbeats 1156000 in
set_option cbv.maxSteps 1990000 in
set_option maxRecDepth 13450 in
/-- The steps from exported functions to the canonical ones, evaluated, and the names that each calls. -/
theorem raw_steps_7 :
    Step.chain .le rawSteps_9 raw_9 = Step.chain .eq [] source_9 := by
  cbv

set_option maxHeartbeats 676000 in
set_option cbv.maxSteps 790000 in
set_option maxRecDepth 7450 in
/-- The steps from exported functions to the canonical ones, evaluated, and the names that each calls. -/
theorem raw_steps_8 :
    Step.chain .le rawSteps_10 raw_10 = Step.chain .eq [] source_10 := by
  cbv

theorem raw_bound_0 : Bound .eq raw_0 source_0 :=
  Step.bound_of_chain _ _ raw_steps_0.2.1 rfl

theorem raw_bound_1 : Bound .le raw_1 source_1 :=
  Step.bound_of_chain _ _ raw_steps_0.2.2.2 rfl

theorem raw_bound_2 : Bound .le raw_2 source_2 :=
  Step.bound_of_chain _ _ raw_steps_1.1 rfl

theorem raw_bound_3 : Bound .le raw_3 source_3 :=
  Step.bound_of_chain _ _ raw_steps_1.2 rfl

theorem raw_bound_4 : Bound .le raw_4 source_4 :=
  Step.bound_of_chain _ _ raw_steps_2 rfl

theorem raw_bound_5 : Bound .le raw_5 source_5 :=
  Step.bound_of_chain _ _ raw_steps_3 rfl

theorem raw_bound_6 : Bound .le raw_6 source_6 :=
  Step.bound_of_chain _ _ raw_steps_4 rfl

theorem raw_bound_7 : Bound .le raw_7 source_7 :=
  Step.bound_of_chain _ _ raw_steps_5 rfl

theorem raw_bound_8 : Bound .ub raw_8 source_8 :=
  Step.bound_of_chain _ _ raw_steps_6 rfl

theorem raw_bound_9 : Bound .le raw_9 source_9 :=
  Step.bound_of_chain _ _ raw_steps_7 rfl

theorem raw_bound_10 : Bound .le raw_10 source_10 :=
  Step.bound_of_chain _ _ raw_steps_8 rfl

theorem rawRefs : _root_.Air2Lean.Eval.refs program.funcs = _root_.Air2Lean.Eval.refs rawProgram.funcs :=
  refs_of_shells rawShells

-- The exported program's step policy.
theorem rawPolicies_row_0 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_0
    ⟨10, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_1 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_1
    ⟨4, true, true, false, false, [10, 16, 2], [5], [10, 16, 5, 2]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_2 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_2
    ⟨7, true, true, false, false, [10, 13, 2], [11], [10, 13, 11, 2]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_3 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_3
    ⟨5, true, true, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_4 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_4
    ⟨11, true, true, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_5 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_5
    ⟨3, true, true, false, false, [], [], [17]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_6 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_6
    ⟨0, true, true, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_7 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_7
    ⟨6, true, true, false, false, [10, 10, 14, 14, 2, 2, 2], [0, 0], [10, 10, 14, 0, 14, 0, 2, 2, 2]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_8 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_8
    ⟨8, true, true, false, false, [10, 15, 15, 2, 2, 2], [3, 3], [10, 15, 3, 15, 3, 2, 2, 2, 17, 17, 17]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_9 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_9
    ⟨9, true, true, false, false, [10, 10, 12, 12, 2, 2, 2], [1, 1], [10, 10, 12, 1, 12, 1, 2, 2, 2]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_10 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_10
    ⟨1, true, true, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_all : _root_.Air2Lean.Eval.Rows policies_codes (_root_.Air2Lean.Eval.refs program.funcs) rawProgram.funcs.toList policies_rows :=
  ⟨rawPolicies_row_0, rawPolicies_row_1, rawPolicies_row_2, rawPolicies_row_3, rawPolicies_row_4, rawPolicies_row_5, rawPolicies_row_6, rawPolicies_row_7, rawPolicies_row_8, rawPolicies_row_9, rawPolicies_row_10, trivial⟩

theorem rawPolicies : rawProgram.tickPolicies =
    #[("atomic.Value(u32).init", { loop := false, entry := false, frame := false }),
      ("atomics.mpRelAcq", { loop := true, entry := false, frame := false }),
      ("atomics.mpRelaxed", { loop := true, entry := false, frame := false }),
      ("atomics.mpWriter", { loop := true, entry := false, frame := false }),
      ("atomics.mpWriterRelaxed", { loop := true, entry := false, frame := false }),
      ("atomics.push", { loop := true, entry := false, frame := false }),
      ("atomics.sb", { loop := true, entry := false, frame := false }),
      ("atomics.sbRelaxed", { loop := true, entry := false, frame := false }),
      ("atomics.stackPush", { loop := true, entry := false, frame := false }),
      ("atomics.twoPlusTwoW", { loop := true, entry := false, frame := false }),
      ("atomics.ww", { loop := true, entry := false, frame := false })] :=
  _root_.Air2Lean.Eval.tickPolicies_of policies_order rawRefs rawPolicies_all
    (by decide +kernel) (by decide +kernel) rfl policies_table

theorem rawFuncs_names : (rawProgram.funcs.toList.map (·.name)).Nodup := names_of_shells rawShells policies_names

theorem rawLookup_0 : rawProgram.lookup "atomic.Value(u32).init" = some raw_0 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 0 rfl rfl
theorem rawTick_0 : rawProgram.tickPolicy "atomic.Value(u32).init" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 0 rfl
theorem rawLookup_1 : rawProgram.lookup "atomics.mpRelAcq" = some raw_1 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 1 rfl rfl
theorem rawTick_1 : rawProgram.tickPolicy "atomics.mpRelAcq" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 1 rfl
theorem rawLookup_2 : rawProgram.lookup "atomics.mpRelaxed" = some raw_2 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 2 rfl rfl
theorem rawTick_2 : rawProgram.tickPolicy "atomics.mpRelaxed" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 2 rfl
theorem rawLookup_3 : rawProgram.lookup "atomics.mpWriter" = some raw_3 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 3 rfl rfl
theorem rawTick_3 : rawProgram.tickPolicy "atomics.mpWriter" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 3 rfl
theorem rawLookup_4 : rawProgram.lookup "atomics.mpWriterRelaxed" = some raw_4 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 4 rfl rfl
theorem rawTick_4 : rawProgram.tickPolicy "atomics.mpWriterRelaxed" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 4 rfl
theorem rawLookup_5 : rawProgram.lookup "atomics.push" = some raw_5 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 5 rfl rfl
theorem rawTick_5 : rawProgram.tickPolicy "atomics.push" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 5 rfl
theorem rawLookup_6 : rawProgram.lookup "atomics.sb" = some raw_6 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 6 rfl rfl
theorem rawTick_6 : rawProgram.tickPolicy "atomics.sb" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 6 rfl
theorem rawLookup_7 : rawProgram.lookup "atomics.sbRelaxed" = some raw_7 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 7 rfl rfl
theorem rawTick_7 : rawProgram.tickPolicy "atomics.sbRelaxed" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 7 rfl
theorem rawLookup_8 : rawProgram.lookup "atomics.stackPush" = some raw_8 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 8 rfl rfl
theorem rawTick_8 : rawProgram.tickPolicy "atomics.stackPush" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 8 rfl
theorem rawLookup_9 : rawProgram.lookup "atomics.twoPlusTwoW" = some raw_9 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 9 rfl rfl
theorem rawTick_9 : rawProgram.tickPolicy "atomics.twoPlusTwoW" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 9 rfl
theorem rawLookup_10 : rawProgram.lookup "atomics.ww" = some raw_10 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 10 rfl rfl
theorem rawTick_10 : rawProgram.tickPolicy "atomics.ww" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 10 rfl

def rawNames_eq : Table := ["atomic.Value(u32).init"]

def rawCalled_eq : Table := rawNames_eq

set_option maxHeartbeats 400000 in
theorem raw_run_eq {n : String} (hn : n ∈ rawNames_eq) (args : List Value) :
    (run rawProgram n args) = (run program n args) :=
  have h : Linked .eq rawProgram program rawNames_eq := ⟨⟨raw_0, source_0, rawLookup_0, lookup_atomic_Value_u32_init, raw_bound_0.mono (by decide)⟩, trivial⟩
  run_linked (r := .eq) (called := rawCalled_eq) h rawAlike (samePolicy_of ⟨rawTick_0.trans tick_atomic_Value_u32_init.symm, trivial⟩)
    (closed_of_calls ⟨⟨raw_0, false, _, rawLookup_0, raw_steps_0.2.2.1, .inl rfl, by decide +kernel⟩, trivial⟩)
    (closed_of_calls ⟨⟨source_0, false, _, lookup_atomic_Value_u32_init, raw_steps_0.1, .inl rfl, by decide +kernel⟩, trivial⟩)
    (fun _ h => .inl h) hn args

set_option maxHeartbeats 400000 in
theorem rawClosedTable : Closed program table (table ++ []) = true :=
  closed_of_calls ⟨⟨source_0, false, _, lookup_atomic_Value_u32_init, raw_steps_0.1, .inl rfl, by decide +kernel⟩, trivial⟩

/-- `atomic.Value(u32).init`, as exported. -/
theorem atomic_Value_u32_init_raw (p0 : BitVec 32) (m : Zig.Mem) :
    (run rawProgram "atomic.Value(u32).init" [(Value.int false 32 p0)]).run m =
      (fun v => ((struct_atomic'Value!40!u32!41!.enc v), m)) <$> Atomics.atomic_Value_u32_init p0 := by
  have h : (run program "atomic.Value(u32).init" [(Value.int false 32 p0)]).run m =
      (fun v => ((struct_atomic'Value!40!u32!41!.enc v), m)) <$> Atomics.atomic_Value_u32_init p0 := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact atomic_Value_u32_init_run p0 m
  rw [raw_run_eq (n := "atomic.Value(u32).init") (by decide) [(Value.int false 32 p0)]]
  exact h

instance : Environment Atomics.Tgt rawProgram := .empty (by decide +kernel)

theorem rawOpen : openCall Atomics.Tgt program = openCall Atomics.Tgt rawProgram :=
  openCall_of_shells rawShells rfl (.inl (by decide +kernel))

def rawTable_le : Table := ["atomic.Value(u32).init"]

def rawConc_le : Table := ["atomics.mpRelAcq", "atomics.mpRelaxed", "atomics.mpWriter", "atomics.mpWriterRelaxed", "atomics.push", "atomics.sb", "atomics.sbRelaxed", "atomics.twoPlusTwoW", "atomics.ww"]

set_option maxHeartbeats 400000 in
theorem raw_conc_le (n : String) (args : List Value) :
    RlM .le (runConc Atomics.Tgt rawProgram rawTable_le rawConc_le n args) (runConc Atomics.Tgt program table concTable n args) :=
  have h : Linked .le rawProgram program rawTable_le := ⟨⟨raw_0, source_0, rawLookup_0, lookup_atomic_Value_u32_init, raw_bound_0.mono (by decide)⟩, trivial⟩
  have hc : Linked .le rawProgram program rawConc_le := ⟨⟨raw_1, source_1, rawLookup_1, lookup_mpRelAcq, raw_bound_1.mono (by decide)⟩, ⟨⟨raw_2, source_2, rawLookup_2, lookup_mpRelaxed, raw_bound_2.mono (by decide)⟩, ⟨⟨raw_3, source_3, rawLookup_3, lookup_mpWriter, raw_bound_3.mono (by decide)⟩, ⟨⟨raw_4, source_4, rawLookup_4, lookup_mpWriterRelaxed, raw_bound_4.mono (by decide)⟩, ⟨⟨raw_5, source_5, rawLookup_5, lookup_push, raw_bound_5.mono (by decide)⟩, ⟨⟨raw_6, source_6, rawLookup_6, lookup_sb, raw_bound_6.mono (by decide)⟩, ⟨⟨raw_7, source_7, rawLookup_7, lookup_sbRelaxed, raw_bound_7.mono (by decide)⟩, ⟨⟨raw_9, source_9, rawLookup_9, lookup_twoPlusTwoW, raw_bound_9.mono (by decide)⟩, ⟨⟨raw_10, source_10, rawLookup_10, lookup_ww, raw_bound_10.mono (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hr := runConc_linked (r := .le) Atomics.Tgt h rawAlike (samePolicy_of ⟨rawTick_0.trans tick_atomic_Value_u32_init.symm, trivial⟩) rawOpen
    hc (samePolicy_of ⟨rawTick_1.trans tick_mpRelAcq.symm, ⟨rawTick_2.trans tick_mpRelaxed.symm, ⟨rawTick_3.trans tick_mpWriter.symm, ⟨rawTick_4.trans tick_mpWriterRelaxed.symm, ⟨rawTick_5.trans tick_push.symm, ⟨rawTick_6.trans tick_sb.symm, ⟨rawTick_7.trans tick_sbRelaxed.symm, ⟨rawTick_9.trans tick_twoPlusTwoW.symm, ⟨rawTick_10.trans tick_ww.symm, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩) n args
  RlM.trans hr (RlM.of_le (by decide) (runConc_names_le (by decide) (by decide) (by decide) n args))

set_option maxHeartbeats 400000 in
theorem raw_conc_ub (n : String) (args : List Value) :
    RlM .ub (runConc Atomics.Tgt rawProgram table concTable n args) (runConc Atomics.Tgt program table concTable n args) :=
  have h : Linked .ub rawProgram program table := ⟨⟨raw_0, source_0, rawLookup_0, lookup_atomic_Value_u32_init, raw_bound_0.mono (by decide)⟩, trivial⟩
  have hc : Linked .ub rawProgram program concTable := ⟨⟨raw_1, source_1, rawLookup_1, lookup_mpRelAcq, raw_bound_1.mono (by decide)⟩, ⟨⟨raw_2, source_2, rawLookup_2, lookup_mpRelaxed, raw_bound_2.mono (by decide)⟩, ⟨⟨raw_3, source_3, rawLookup_3, lookup_mpWriter, raw_bound_3.mono (by decide)⟩, ⟨⟨raw_4, source_4, rawLookup_4, lookup_mpWriterRelaxed, raw_bound_4.mono (by decide)⟩, ⟨⟨raw_5, source_5, rawLookup_5, lookup_push, raw_bound_5.mono (by decide)⟩, ⟨⟨raw_6, source_6, rawLookup_6, lookup_sb, raw_bound_6.mono (by decide)⟩, ⟨⟨raw_7, source_7, rawLookup_7, lookup_sbRelaxed, raw_bound_7.mono (by decide)⟩, ⟨⟨raw_8, source_8, rawLookup_8, lookup_stackPush, raw_bound_8.mono (by decide)⟩, ⟨⟨raw_9, source_9, rawLookup_9, lookup_twoPlusTwoW, raw_bound_9.mono (by decide)⟩, ⟨⟨raw_10, source_10, rawLookup_10, lookup_ww, raw_bound_10.mono (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hr := runConc_linked (r := .ub) Atomics.Tgt h rawAlike (samePolicy_of ⟨rawTick_0.trans tick_atomic_Value_u32_init.symm, trivial⟩) rawOpen
    hc (samePolicy_of ⟨rawTick_1.trans tick_mpRelAcq.symm, ⟨rawTick_2.trans tick_mpRelaxed.symm, ⟨rawTick_3.trans tick_mpWriter.symm, ⟨rawTick_4.trans tick_mpWriterRelaxed.symm, ⟨rawTick_5.trans tick_push.symm, ⟨rawTick_6.trans tick_sb.symm, ⟨rawTick_7.trans tick_sbRelaxed.symm, ⟨rawTick_8.trans tick_stackPush.symm, ⟨rawTick_9.trans tick_twoPlusTwoW.symm, ⟨rawTick_10.trans tick_ww.symm, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩) n args
  hr

/-- `atomics.mpRelAcq`, as exported. -/
theorem mpRelAcq_raw  :
    Lean.Order.PartialOrder.rel (runConc Atomics.Tgt rawProgram rawTable_le rawConc_le "atomics.mpRelAcq" [])
      ((fun v => (Value.ofExcept (fun x => (Value.int false 32 x)) v)) <$> Atomics.mpRelAcq ) :=
  RlM.trans (r := .le) (raw_conc_le "atomics.mpRelAcq" [])
    (RlM.of_le (by decide) (mpRelAcq_sound ))

/-- `atomics.mpRelaxed`, as exported. -/
theorem mpRelaxed_raw  :
    Lean.Order.PartialOrder.rel (runConc Atomics.Tgt rawProgram rawTable_le rawConc_le "atomics.mpRelaxed" [])
      ((fun v => (Value.ofExcept (fun x => (Value.int false 32 x)) v)) <$> Atomics.mpRelaxed ) :=
  RlM.trans (r := .le) (raw_conc_le "atomics.mpRelaxed" [])
    (RlM.of_le (by decide) (mpRelaxed_sound ))

/-- `atomics.mpWriter`, as exported. -/
theorem mpWriter_raw (p0 : Zig.Ptr) :
    Lean.Order.PartialOrder.rel (runConc Atomics.Tgt rawProgram rawTable_le rawConc_le "atomics.mpWriter" [(Value.ptr p0)])
      ((fun _ => Value.void) <$> Atomics.mpWriter p0) :=
  RlM.trans (r := .le) (raw_conc_le "atomics.mpWriter" [(Value.ptr p0)])
    (RlM.of_eq (mpWriter_run p0))

/-- `atomics.mpWriterRelaxed`, as exported. -/
theorem mpWriterRelaxed_raw (p0 : Zig.Ptr) :
    Lean.Order.PartialOrder.rel (runConc Atomics.Tgt rawProgram rawTable_le rawConc_le "atomics.mpWriterRelaxed" [(Value.ptr p0)])
      ((fun _ => Value.void) <$> Atomics.mpWriterRelaxed p0) :=
  RlM.trans (r := .le) (raw_conc_le "atomics.mpWriterRelaxed" [(Value.ptr p0)])
    (RlM.of_eq (mpWriterRelaxed_run p0))

/-- `atomics.push`, as exported. -/
theorem push_raw (p0 : Zig.Ptr) :
    Lean.Order.PartialOrder.rel (runConc Atomics.Tgt rawProgram rawTable_le rawConc_le "atomics.push" [(Value.ptr p0)])
      ((fun _ => Value.void) <$> Atomics.push p0) :=
  RlM.trans (r := .le) (raw_conc_le "atomics.push" [(Value.ptr p0)])
    (RlM.of_eq (push_run p0))

/-- `atomics.sb`, as exported. -/
theorem sb_raw (p0 : Zig.Ptr) :
    Lean.Order.PartialOrder.rel (runConc Atomics.Tgt rawProgram rawTable_le rawConc_le "atomics.sb" [(Value.ptr p0)])
      ((fun _ => Value.void) <$> Atomics.sb p0) :=
  RlM.trans (r := .le) (raw_conc_le "atomics.sb" [(Value.ptr p0)])
    (RlM.of_eq (sb_run p0))

/-- `atomics.sbRelaxed`, as exported. -/
theorem sbRelaxed_raw  :
    Lean.Order.PartialOrder.rel (runConc Atomics.Tgt rawProgram rawTable_le rawConc_le "atomics.sbRelaxed" [])
      ((fun v => (Value.ofExcept (fun x => (Value.int false 32 x)) v)) <$> Atomics.sbRelaxed ) :=
  RlM.trans (r := .le) (raw_conc_le "atomics.sbRelaxed" [])
    (RlM.of_le (by decide) (sbRelaxed_sound ))

/-- `atomics.stackPush`, as exported. -/
theorem stackPush_raw  :
    UbM (runConc Atomics.Tgt rawProgram table concTable "atomics.stackPush" [])
      ((fun v => (Value.ofExcept (fun x => (Value.int false 32 x)) v)) <$> Atomics.stackPush ) :=
  RlM.trans (r := .ub) (raw_conc_ub "atomics.stackPush" [])
    (RlM.of_le (by decide) (stackPush_sound ))

/-- `atomics.twoPlusTwoW`, as exported. -/
theorem twoPlusTwoW_raw  :
    Lean.Order.PartialOrder.rel (runConc Atomics.Tgt rawProgram rawTable_le rawConc_le "atomics.twoPlusTwoW" [])
      ((fun v => (Value.ofExcept (fun x => (Value.int false 32 x)) v)) <$> Atomics.twoPlusTwoW ) :=
  RlM.trans (r := .le) (raw_conc_le "atomics.twoPlusTwoW" [])
    (RlM.of_le (by decide) (twoPlusTwoW_sound ))

/-- `atomics.ww`, as exported. -/
theorem ww_raw (p0 : Zig.Ptr) :
    Lean.Order.PartialOrder.rel (runConc Atomics.Tgt rawProgram rawTable_le rawConc_le "atomics.ww" [(Value.ptr p0)])
      ((fun _ => Value.void) <$> Atomics.ww p0) :=
  RlM.trans (r := .le) (raw_conc_le "atomics.ww" [(Value.ptr p0)])
    (RlM.of_eq (ww_run p0))

end Atomics.AirCert
