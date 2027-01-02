-- air2lean AIR semantics certificate (docs/air-semantics.md). Generated; do not edit.
import Air2Lean.Sem
import Air2Lean.SemLoop
import Air2Lean.SemRun
import Air2Lean.CertEquations
import Air2Lean.PolicyTable
import Air2Lean.CertCallees
import Air2Lean.CertAnswers
import Air2Lean.SemDispatch
import Air2Lean.SemSelector
import Air2Lean.SemSched
import Air2Lean.SemPackedAtomic
import Air2Lean.CertPacked
import Air2Lean.SemNames
import Air2Lean.SemStruct
import Air2Lean.SemTuple
import Air2Lean.SemArray
import Air2Lean.SemHandle
import Proofs.Threads.Gen

set_option linter.unusedSimpArgs false

noncomputable section

namespace Threads.AirCert

open Air2Lean Air2Lean.Sem

/-! Certified: `atomic.Value(threads.Phase).init`, `atomic.Value(u32).init`, `threads.bump`, `threads.claim`, `threads.claimOnce`, `threads.disjoint`, `threads.parallelCounter`, `threads.race`, `threads.swapFlag`, `threads.writeFlag`, `threads.xchgRace`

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

* `atomic.Value(threads.Phase).init` trusted-Canon: none
* `atomic.Value(u32).init` trusted-Canon: none
* `threads.bump` trusted-Canon: none
* `threads.claim` trusted-Canon: none
* `threads.claimOnce` trusted-Canon: none
* `threads.disjoint` trusted-Canon: none
* `threads.parallelCounter` trusted-Canon: none
* `threads.race` trusted-Canon: none
* `threads.swapFlag` trusted-Canon: none
* `threads.writeFlag` trusted-Canon: none
* `threads.xchgRace` trusted-Canon: none

The rewrites below are bound only up to `≼` (`CanonCertificate.boundRel`). A run that
is neither stuck nor illegal before the rewrite has the same outcome after it. A claim
of no illegal behaviour must still treat these rewrites as trusted.

* `threads.parallelCounter` ub-refined-Canon: itemReads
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

noncomputable def shared_1 : (@_root_.Array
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
"idle"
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
"busy"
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
"done"
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 2)
(@_root_.instOfNat
(nat_lit 2))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Int))))))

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

noncomputable def shared_3 : @_root_.Air2Lean.Layout :=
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

noncomputable def shared_4 : @_root_.Air2Lean.Layout :=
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

noncomputable def shared_5 : @_root_.Air2Lean.Layout :=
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

noncomputable def shared_6 : @_root_.Air2Lean.Layout :=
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

noncomputable def shared_7 : @_root_.Air2Lean.RawValues :=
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

noncomputable def shared_8 : @_root_.Air2Lean.Ty :=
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

noncomputable def shared_9 : (@_root_.Array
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

noncomputable def shared_11 : @_root_.Air2Lean.Layout :=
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

noncomputable def shared_12 : @_root_.Air2Lean.Layout :=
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

noncomputable def shared_13 : @_root_.Air2Lean.Layout :=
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

noncomputable def shared_14 : @_root_.Air2Lean.Layout :=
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

noncomputable def shared_15 : @_root_.Air2Lean.Layout :=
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

noncomputable def shared_16 : @_root_.Air2Lean.Layout :=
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

noncomputable def shared_17 : @_root_.Air2Lean.Layout :=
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

noncomputable def shared_18 : @_root_.Air2Lean.Layout :=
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

noncomputable def shared_19 : @_root_.Air2Lean.Layout :=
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
(@_root_.Prod
@_root_.String
@_root_.Nat)) :=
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
"flag"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3))))
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"val"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))))

noncomputable def shared_23 : (@_root_.Array
@_root_.Air2Lean.Ty) :=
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
(@_root_.Air2Lean.Ty.errorUnion
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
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
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19))))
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
(@_root_.Air2Lean.Ty.tuple
(@_root_.List.toArray
@_root_.Nat
(@_root_.List.cons
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.List.nil
@_root_.Nat))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.errorUnion
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn (Thread.SpawnConfig, struct { *threads.RaceCtx }) error{LockedMemoryLimitExceeded,OutOfMemory,SystemResources,ThreadQuotaExceeded,Unexpected}!Thread")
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
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10))))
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
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11))))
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
(nat_lit 20)
(@_root_.instOfNatNat
(nat_lit 20))))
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
(@_root_.Air2Lean.Ty.other
"fn (Thread) void")
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.struct
"threads.RaceCtx"
"auto"
shared_22)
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
(nat_lit 22)
(@_root_.instOfNatNat
(nat_lit 22))))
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
(nat_lit 23)
(@_root_.instOfNatNat
(nat_lit 23))))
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
(nat_lit 24)
(@_root_.instOfNatNat
(nat_lit 24))))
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
(nat_lit 25)
(@_root_.instOfNatNat
(nat_lit 25))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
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
(nat_lit 27)
(@_root_.instOfNatNat
(nat_lit 27))))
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
(nat_lit 28)
(@_root_.instOfNatNat
(nat_lit 28))))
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
(nat_lit 29)
(@_root_.instOfNatNat
(nat_lit 29))))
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
"free"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 31)
(@_root_.instOfNatNat
(nat_lit 31))))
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
(nat_lit 32)
(@_root_.instOfNatNat
(nat_lit 32))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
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
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 35)
(@_root_.instOfNatNat
(nat_lit 35))))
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
@_root_.Air2Lean.Ty))))))))))))))))))))))))))))))))))))))

noncomputable def shared_24 : (@_root_.Array
@_root_.Air2Lean.Layout) :=
(@_root_.List.toArray
@_root_.Air2Lean.Layout
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_2
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_13
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_4
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_14
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_15
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_6
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_16
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_17
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_18
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_14
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_19
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_19
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_6
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_6
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_12
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_12
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_14
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_20
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_20
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_6
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_21
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_6
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_17
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_17
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_17
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_17
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_6
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_6
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_6
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_6
(@_root_.List.nil
@_root_.Air2Lean.Layout))))))))))))))))))))))))))))))))))))))

attribute [local air_sem] shared_0 shared_1 shared_2 shared_3 shared_4 shared_5 shared_6 shared_7 shared_8 shared_9 shared_10 shared_11 shared_12 shared_13 shared_14 shared_15 shared_16 shared_17 shared_18 shared_19 shared_20 shared_21 shared_22 shared_23 shared_24

noncomputable def source_0 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
shared_0
"atomic.Value(threads.Phase).init"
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
(@_root_.Air2Lean.Ty.enum
"threads.Phase"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
@_root_.Bool.true
shared_1)
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.struct
"atomic.Value(threads.Phase)"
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
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.int
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 32)
(@_root_.instOfNatNat
(nat_lit 32))))
(@_root_.List.nil
@_root_.Air2Lean.Ty)))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Layout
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
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_6
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_2
(@_root_.List.nil
@_root_.Air2Lean.Layout)))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Global
(@_root_.List.nil
@_root_.Air2Lean.Global))
(@_root_.List.toArray
@_root_.Air2Lean.Identity.Record
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"atomic.Value(threads.Phase).init"
(@_root_.Option.some
@_root_.String
"std")
"atomic.Value(threads.Phase).init"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"threads.Phase"
(@_root_.Option.some
@_root_.String
"root")
"threads.Phase"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"atomic.Value(threads.Phase)"
(@_root_.Option.some
@_root_.String
"std")
"atomic.Value(threads.Phase)"
(@_root_.Option.none
@_root_.String))
(@_root_.List.nil
@_root_.Air2Lean.Identity.Record)))))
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
shared_7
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
shared_8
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
shared_2
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_3
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_4
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_6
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
shared_7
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
"threads.bump"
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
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
"i")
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.Air2Lean.Op.loop
(@_root_.List.toArray
@_root_.Air2Lean.Inst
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
(@_root_.Air2Lean.Op.block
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
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.cmp
@_root_.Air2Lean.CmpOp.lt
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))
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
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.Air2Lean.Op.condBr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9))))
(@_root_.List.toArray
@_root_.Air2Lean.Inst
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))))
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
(nat_lit 29)
(@_root_.instOfNatNat
(nat_lit 29)))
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
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.Air2Lean.Op.load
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
(nat_lit 30)
(@_root_.instOfNatNat
(nat_lit 30)))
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
(@_root_.Air2Lean.Op.block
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
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"self")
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
"operand")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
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
(nat_lit 33)
(@_root_.instOfNatNat
(nat_lit 33)))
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
(nat_lit 5)
(@_root_.instOfNat
(nat_lit 5)))))))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))))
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12))))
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.atomicRmw
@_root_.Air2Lean.RmwOp.add
@_root_.Air2Lean.AtomicOrder.seqCst
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14))))
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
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
(nat_lit 35)
(@_root_.instOfNatNat
(nat_lit 35)))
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13)))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))))))))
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))))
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
(@_root_.Option.none
@_root_.String)
(@_root_.Option.none
@_root_.Air2Lean.Val)))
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))))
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))))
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.arith
@_root_.Air2Lean.ArithOp.add
@_root_.Air2Lean.Mode.checked
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17))))
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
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
(nat_lit 20)
(@_root_.instOfNatNat
(nat_lit 20)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
@_root_.Air2Lean.Val.void))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))))))))))))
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
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
@_root_.Air2Lean.Val.void))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))))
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
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.Air2Lean.Op.repeat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))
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
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.Air2Lean.Op.ret
@_root_.Air2Lean.Val.void))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))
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
(@_root_.Air2Lean.Ty.int
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 32)
(@_root_.instOfNatNat
(nat_lit 32))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.noreturn
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.bool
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
shared_9)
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
(@_root_.Air2Lean.Ty.struct
"threads.CounterCtx"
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
"counter"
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
"n"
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
(@_root_.List.toArray
@_root_.Air2Lean.Layout
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_4
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_2
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_6
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_12
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_3
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.nil
@_root_.Air2Lean.Layout)))))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Global
(@_root_.List.nil
@_root_.Air2Lean.Global))
(@_root_.List.toArray
@_root_.Air2Lean.Identity.Record
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"threads.bump"
(@_root_.Option.some
@_root_.String
"root")
"threads.bump"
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
"threads.CounterCtx"
(@_root_.Option.some
@_root_.String
"root")
"threads.CounterCtx"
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
shared_7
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
"threads.claim"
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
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
"self")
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
"expected_value")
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
(nat_lit 0)
(@_root_.instOfNat
(nat_lit 0)))))))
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
"new_value")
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
"success_order")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.enumTag
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 4)
(@_root_.instOfNat
(nat_lit 4)))))))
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
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"fail_order")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.enumTag
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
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
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))))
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
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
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
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.Air2Lean.Op.cmpxchg
@_root_.Bool.false
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5))))
(@_root_.Air2Lean.Val.enumTag
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 0)
(@_root_.instOfNat
(nat_lit 0))))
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
(nat_lit 1))))
@_root_.Air2Lean.AtomicOrder.acqRel
@_root_.Air2Lean.AtomicOrder.acquire))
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))))))))))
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
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12)))
(@_root_.Air2Lean.Op.isNull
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
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
(@_root_.Air2Lean.Op.condBr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8))))
(@_root_.List.toArray
@_root_.Air2Lean.Inst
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
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13)))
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
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14)))
(@_root_.Air2Lean.Op.load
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
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15)))
(@_root_.Air2Lean.Op.block
(@_root_.List.toArray
@_root_.Air2Lean.Inst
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
(nat_lit 34)
(@_root_.instOfNatNat
(nat_lit 34)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"operand")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15)))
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
"order")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.enumTag
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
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
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17)))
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
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15)))
(@_root_.Air2Lean.Op.atomicRmw
@_root_.Air2Lean.RmwOp.add
@_root_.Air2Lean.AtomicOrder.monotonic
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13))))
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15)))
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
(nat_lit 37)
(@_root_.instOfNatNat
(nat_lit 37)))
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
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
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
@_root_.Air2Lean.Inst))))))))))))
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
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
@_root_.Air2Lean.Val.void))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))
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
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
@_root_.Air2Lean.Val.void))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))))))))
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
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
(@_root_.Air2Lean.Op.ret
@_root_.Air2Lean.Val.void))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))
(@_root_.List.toArray
@_root_.Air2Lean.Ty
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18))))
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
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.optional
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.enum
"threads.Phase"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15)))
@_root_.Bool.true
shared_1)
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.enum
"builtin.AtomicOrder"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 20)
(@_root_.instOfNatNat
(nat_lit 20)))
@_root_.Bool.true
shared_9)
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.noreturn
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.bool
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
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 21)
(@_root_.instOfNatNat
(nat_lit 21))))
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
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.struct
"threads.ClaimCtx"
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
"phase"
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
"wins"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat))))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.struct
"atomic.Value(threads.Phase)"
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7))))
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
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))))
(@_root_.List.nil
@_root_.Air2Lean.Ty))))))))))))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Layout
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_4
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_13
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_2
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_6
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_2
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_12
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_3
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_3
(@_root_.List.nil
@_root_.Air2Lean.Layout))))))))))))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Global
(@_root_.List.nil
@_root_.Air2Lean.Global))
(@_root_.List.toArray
@_root_.Air2Lean.Identity.Record
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"threads.claim"
(@_root_.Option.some
@_root_.String
"root")
"threads.claim"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"threads.Phase"
(@_root_.Option.some
@_root_.String
"root")
"threads.Phase"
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
"threads.ClaimCtx"
(@_root_.Option.some
@_root_.String
"root")
"threads.ClaimCtx"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"atomic.Value(threads.Phase)"
(@_root_.Option.some
@_root_.String
"std")
"atomic.Value(threads.Phase)"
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
shared_7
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
"threads.claimOnce"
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
"atomic.Value(threads.Phase).init"
@_root_.Bool.false
(@_root_.Option.none
@_root_.String))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.enumTag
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
(nat_lit 44)
(@_root_.instOfNatNat
(nat_lit 44)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"phase")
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
(nat_lit 45)
(@_root_.instOfNatNat
(nat_lit 45)))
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
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
@_root_.Air2Lean.Op.alloc)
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
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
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
(nat_lit 47)
(@_root_.instOfNatNat
(nat_lit 47)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"wins")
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
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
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
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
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
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12)))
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
"ctx")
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
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13)))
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))))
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
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"Thread.spawn__anon_2fe511292441"
@_root_.Bool.false
(@_root_.Option.some
@_root_.String
"threads.claim"))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.agg
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16)))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17)))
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
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11))))
(@_root_.List.nil
@_root_.Air2Lean.Val))))))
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
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19)))
(@_root_.Air2Lean.Op.try
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12))))
(@_root_.List.toArray
@_root_.Air2Lean.Inst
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
(nat_lit 20)
(@_root_.instOfNatNat
(nat_lit 20)))
(@_root_.Air2Lean.Op.errCode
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))))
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
(nat_lit 21)
(@_root_.instOfNatNat
(nat_lit 21)))
(@_root_.Air2Lean.Op.bitcast
@_root_.Bool.false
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
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.wrapErr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15))))))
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
(nat_lit 22)
(@_root_.instOfNatNat
(nat_lit 22)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))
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
"h1")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13)))))))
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))))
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
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13)))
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))))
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
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"Thread.spawn__anon_2fe511292441"
@_root_.Bool.false
(@_root_.Option.some
@_root_.String
"threads.claim"))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.agg
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16)))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17)))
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
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18))))
(@_root_.List.nil
@_root_.Air2Lean.Val))))))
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
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19)))
(@_root_.Air2Lean.Op.try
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
(nat_lit 21)
(@_root_.instOfNatNat
(nat_lit 21)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 20)
(@_root_.instOfNatNat
(nat_lit 20)))
(@_root_.Air2Lean.Op.errCode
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
(nat_lit 56)
(@_root_.instOfNatNat
(nat_lit 56)))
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
(nat_lit 22)
(@_root_.instOfNatNat
(nat_lit 22)))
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
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13))))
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))))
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
(nat_lit 21)
(@_root_.instOfNatNat
(nat_lit 21)))
(@_root_.Air2Lean.Op.bitcast
@_root_.Bool.false
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 21)
(@_root_.instOfNatNat
(nat_lit 21))))))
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
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.wrapErr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 23)
(@_root_.instOfNatNat
(nat_lit 23))))))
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
(nat_lit 22)
(@_root_.instOfNatNat
(nat_lit 22)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 24)
(@_root_.instOfNatNat
(nat_lit 24))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))))))))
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
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"h2")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 20)
(@_root_.instOfNatNat
(nat_lit 20)))))))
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
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))))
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
(nat_lit 26)
(@_root_.instOfNatNat
(nat_lit 26)))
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
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13))))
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
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))))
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
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))))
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
(nat_lit 20)
(@_root_.instOfNatNat
(nat_lit 20))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))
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
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))))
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
(nat_lit 26)
(@_root_.instOfNatNat
(nat_lit 26)))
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
(nat_lit 29)
(@_root_.instOfNatNat
(nat_lit 29)))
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
"self")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 28)
(@_root_.instOfNatNat
(nat_lit 28)))))))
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
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"order")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.enumTag
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 27)
(@_root_.instOfNatNat
(nat_lit 27)))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))))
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
(nat_lit 30)
(@_root_.instOfNatNat
(nat_lit 30)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 28)
(@_root_.instOfNatNat
(nat_lit 28))))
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
(nat_lit 31)
(@_root_.instOfNatNat
(nat_lit 31)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.Air2Lean.Op.atomicLoad
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 30)
(@_root_.instOfNatNat
(nat_lit 30))))
@_root_.Air2Lean.AtomicOrder.seqCst))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))))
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
(nat_lit 22)
(@_root_.instOfNatNat
(nat_lit 22)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 29)
(@_root_.instOfNatNat
(nat_lit 29)))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 31)
(@_root_.instOfNatNat
(nat_lit 31))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))))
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
(nat_lit 33)
(@_root_.instOfNatNat
(nat_lit 33)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 31)
(@_root_.instOfNatNat
(nat_lit 31)))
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
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))))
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
"order")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.enumTag
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 27)
(@_root_.instOfNatNat
(nat_lit 27)))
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
(nat_lit 34)
(@_root_.instOfNatNat
(nat_lit 34)))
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
(nat_lit 37)
(@_root_.instOfNatNat
(nat_lit 37)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 22)
(@_root_.instOfNatNat
(nat_lit 22)))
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
(nat_lit 38)
(@_root_.instOfNatNat
(nat_lit 38)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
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
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.Air2Lean.Op.arith
@_root_.Air2Lean.ArithOp.add
@_root_.Air2Lean.Mode.checked
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 29)
(@_root_.instOfNatNat
(nat_lit 29))))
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
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.wrapErrPayload
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 39)
(@_root_.instOfNatNat
(nat_lit 39))))))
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
(nat_lit 22)
(@_root_.instOfNatNat
(nat_lit 22)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 40)
(@_root_.instOfNatNat
(nat_lit 40))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))))))))))))))))))))))))))))))))))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Ty
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.errorUnion
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 21)
(@_root_.instOfNatNat
(nat_lit 21)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9))))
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
(@_root_.Air2Lean.Ty.struct
"atomic.Value(threads.Phase)"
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
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn (threads.Phase) atomic.Value(threads.Phase)")
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.enum
"threads.Phase"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
@_root_.Bool.true
shared_1)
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
(nat_lit 35)
(@_root_.instOfNatNat
(nat_lit 35))))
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
(nat_lit 20)
(@_root_.instOfNatNat
(nat_lit 20)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn (Thread.SpawnConfig, struct { *threads.ClaimCtx }) error{LockedMemoryLimitExceeded,OutOfMemory,SystemResources,ThreadQuotaExceeded,Unexpected}!Thread")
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
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17))))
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
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18))))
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
(nat_lit 36)
(@_root_.instOfNatNat
(nat_lit 36))))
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
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19))))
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.enum
"builtin.AtomicOrder"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 38)
(@_root_.instOfNatNat
(nat_lit 38)))
@_root_.Bool.true
shared_9)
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
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 26)
(@_root_.instOfNatNat
(nat_lit 26))))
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
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.struct
"threads.ClaimCtx"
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
"phase"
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
"wins"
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
"vtable"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 40)
(@_root_.instOfNatNat
(nat_lit 40))))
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
(nat_lit 41)
(@_root_.instOfNatNat
(nat_lit 41))))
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
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 44)
(@_root_.instOfNatNat
(nat_lit 44))))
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
"resize"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 46)
(@_root_.instOfNatNat
(nat_lit 46))))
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
(nat_lit 47)
(@_root_.instOfNatNat
(nat_lit 47))))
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
(nat_lit 48)
(@_root_.instOfNatNat
(nat_lit 48))))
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
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 51)
(@_root_.instOfNatNat
(nat_lit 51))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 52)
(@_root_.instOfNatNat
(nat_lit 52))))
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
@_root_.Air2Lean.Ty)))))))))))))))))))))))))))))))))))))))))))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Layout
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_13
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_4
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_3
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_6
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_2
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_3
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_6
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_2
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_14
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_15
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_6
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_16
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_17
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_18
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_14
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_19
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_19
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_6
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_6
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_12
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_12
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_14
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_20
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_20
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_6
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_21
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_6
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_17
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_17
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_17
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_17
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_6
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_6
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_6
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_6
(@_root_.List.nil
@_root_.Air2Lean.Layout)))))))))))))))))))))))))))))))))))))))))))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Global
(@_root_.List.nil
@_root_.Air2Lean.Global))
(@_root_.List.toArray
@_root_.Air2Lean.Identity.Record
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"threads.claimOnce"
(@_root_.Option.some
@_root_.String
"root")
"threads.claimOnce"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"atomic.Value(threads.Phase)"
(@_root_.Option.some
@_root_.String
"std")
"atomic.Value(threads.Phase)"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"threads.Phase"
(@_root_.Option.some
@_root_.String
"root")
"threads.Phase"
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
"threads.ClaimCtx"
(@_root_.Option.some
@_root_.String
"root")
"threads.ClaimCtx"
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
"atomic.Value(threads.Phase).init"
(@_root_.Option.some
@_root_.String
"std")
"atomic.Value(threads.Phase).init"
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
"Thread.spawn__anon_2fe511292441"
(@_root_.Option.some
@_root_.String
"std")
"Thread.spawn__anon_2fe511292441"
(@_root_.Option.some
@_root_.String
"2fe511292441497b0b567852805d21ce73cb37b9bc38ad9128983d97ea64831a"))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"threads.claim"
(@_root_.Option.some
@_root_.String
"root")
"threads.claim"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"Thread.spawn__anon_2fe511292441"
(@_root_.Option.some
@_root_.String
"std")
"Thread.spawn__anon_2fe511292441"
(@_root_.Option.some
@_root_.String
"2fe511292441497b0b567852805d21ce73cb37b9bc38ad9128983d97ea64831a"))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"threads.claim"
(@_root_.Option.some
@_root_.String
"root")
"threads.claim"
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
@_root_.Air2Lean.Identity.Record)))))))))))))))))))))))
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
shared_7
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
"threads.disjoint"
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
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.List.nil
@_root_.Nat))))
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.arg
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
(nat_lit 38)
(@_root_.instOfNatNat
(nat_lit 38)))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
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
(nat_lit 39)
(@_root_.instOfNatNat
(nat_lit 39)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"x")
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
(nat_lit 40)
(@_root_.instOfNatNat
(nat_lit 40)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
@_root_.Air2Lean.Op.alloc)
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
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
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
(nat_lit 41)
(@_root_.instOfNatNat
(nat_lit 41)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"y")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))))))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))))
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 44)
(@_root_.instOfNatNat
(nat_lit 44)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 46)
(@_root_.instOfNatNat
(nat_lit 46)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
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
(nat_lit 47)
(@_root_.instOfNatNat
(nat_lit 47)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"Thread.spawn__anon_38b097f79758"
@_root_.Bool.false
(@_root_.Option.some
@_root_.String
"threads.writeFlag"))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.agg
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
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
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11))))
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
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12)))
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
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13)))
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
(nat_lit 48)
(@_root_.instOfNatNat
(nat_lit 48)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14)))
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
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
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15)))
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
(nat_lit 49)
(@_root_.instOfNatNat
(nat_lit 49)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 50)
(@_root_.instOfNatNat
(nat_lit 50)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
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
(nat_lit 51)
(@_root_.instOfNatNat
(nat_lit 51)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"Thread.spawn__anon_38b097f79758"
@_root_.Bool.false
(@_root_.Option.some
@_root_.String
"threads.writeFlag"))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.agg
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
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
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11))))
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
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12)))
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
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13)))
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
(nat_lit 52)
(@_root_.instOfNatNat
(nat_lit 52)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 53)
(@_root_.instOfNatNat
(nat_lit 53)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 54)
(@_root_.instOfNatNat
(nat_lit 54)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14)))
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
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
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15)))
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
(nat_lit 55)
(@_root_.instOfNatNat
(nat_lit 55)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 56)
(@_root_.instOfNatNat
(nat_lit 56)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 57)
(@_root_.instOfNatNat
(nat_lit 57)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 58)
(@_root_.instOfNatNat
(nat_lit 58)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 59)
(@_root_.instOfNatNat
(nat_lit 59)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 60)
(@_root_.instOfNatNat
(nat_lit 60)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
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
(nat_lit 34)
(@_root_.instOfNatNat
(nat_lit 34)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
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
(nat_lit 35)
(@_root_.instOfNatNat
(nat_lit 35)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.arith
@_root_.Air2Lean.ArithOp.add
@_root_.Air2Lean.Mode.wrap
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 33)
(@_root_.instOfNatNat
(nat_lit 33))))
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
(nat_lit 61)
(@_root_.instOfNatNat
(nat_lit 61)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 36)
(@_root_.instOfNatNat
(nat_lit 36)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.wrapErrPayload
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
(nat_lit 37)
(@_root_.instOfNatNat
(nat_lit 37)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 36)
(@_root_.instOfNatNat
(nat_lit 36))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))))))))))))))))))))))))))))))))))))))))))))
shared_23
shared_24
(@_root_.List.toArray
@_root_.Air2Lean.Global
(@_root_.List.nil
@_root_.Air2Lean.Global))
(@_root_.List.toArray
@_root_.Air2Lean.Identity.Record
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"threads.disjoint"
(@_root_.Option.some
@_root_.String
"root")
"threads.disjoint"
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
"threads.RaceCtx"
(@_root_.Option.some
@_root_.String
"root")
"threads.RaceCtx"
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
"Thread.spawn__anon_38b097f79758"
(@_root_.Option.some
@_root_.String
"std")
"Thread.spawn__anon_38b097f79758"
(@_root_.Option.some
@_root_.String
"38b097f797581ae5bb91291b900276e243528d002da5ffd399a1d807cdd9651f"))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"threads.writeFlag"
(@_root_.Option.some
@_root_.String
"root")
"threads.writeFlag"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"Thread.spawn__anon_38b097f79758"
(@_root_.Option.some
@_root_.String
"std")
"Thread.spawn__anon_38b097f79758"
(@_root_.Option.some
@_root_.String
"38b097f797581ae5bb91291b900276e243528d002da5ffd399a1d807cdd9651f"))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"threads.writeFlag"
(@_root_.Option.some
@_root_.String
"root")
"threads.writeFlag"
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
@_root_.Air2Lean.Identity.Record)))))))))))))))))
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
shared_7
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

set_option maxRecDepth 1360 in
noncomputable def source_6 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
shared_0
"threads.parallelCounter"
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
(nat_lit 108)
(@_root_.instOfNatNat
(nat_lit 108)))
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
(nat_lit 109)
(@_root_.instOfNatNat
(nat_lit 109)))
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
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 110)
(@_root_.instOfNatNat
(nat_lit 110)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"counter")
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
(nat_lit 111)
(@_root_.instOfNatNat
(nat_lit 111)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
@_root_.Air2Lean.Op.alloc)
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
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))
(@_root_.Air2Lean.Val.undef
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
(nat_lit 112)
(@_root_.instOfNatNat
(nat_lit 112)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"ctxs")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))))))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 113)
(@_root_.instOfNatNat
(nat_lit 113)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.block
(@_root_.List.toArray
@_root_.Air2Lean.Inst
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
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.Air2Lean.Op.loop
(@_root_.List.toArray
@_root_.Air2Lean.Inst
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
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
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
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12)))
(@_root_.Air2Lean.Op.cmp
@_root_.Air2Lean.CmpOp.lt
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12))))
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 4)
(@_root_.instOfNat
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
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.Air2Lean.Op.condBr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13))))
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
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13)))
(@_root_.Air2Lean.Op.elemPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))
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
(nat_lit 114)
(@_root_.instOfNatNat
(nat_lit 114)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"c")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15)))))))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15))))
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
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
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
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15))))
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
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 117)
(@_root_.instOfNatNat
(nat_lit 117)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 20)
(@_root_.instOfNatNat
(nat_lit 20)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
@_root_.Air2Lean.Val.void))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))))))))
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
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
@_root_.Air2Lean.Val.void))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))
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
(@_root_.Air2Lean.Op.arith
@_root_.Air2Lean.ArithOp.add
@_root_.Air2Lean.Mode.unchecked
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10))))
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
(nat_lit 23)
(@_root_.instOfNatNat
(nat_lit 23)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 22)
(@_root_.instOfNatNat
(nat_lit 22))))))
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
(@_root_.Air2Lean.Op.repeat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 118)
(@_root_.instOfNatNat
(nat_lit 118)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16)))
@_root_.Air2Lean.Op.alloc)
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 25)
(@_root_.instOfNatNat
(nat_lit 25))))
(@_root_.Air2Lean.Val.undef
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
(nat_lit 119)
(@_root_.instOfNatNat
(nat_lit 119)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"handles")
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
(nat_lit 120)
(@_root_.instOfNatNat
(nat_lit 120)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 27)
(@_root_.instOfNatNat
(nat_lit 27)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
@_root_.Air2Lean.Op.alloc)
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 27)
(@_root_.instOfNatNat
(nat_lit 27))))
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
(nat_lit 121)
(@_root_.instOfNatNat
(nat_lit 121)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"started")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 27)
(@_root_.instOfNatNat
(nat_lit 27)))))))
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
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
@_root_.Air2Lean.Op.alloc)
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 29)
(@_root_.instOfNatNat
(nat_lit 29))))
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
(nat_lit 122)
(@_root_.instOfNatNat
(nat_lit 122)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 31)
(@_root_.instOfNatNat
(nat_lit 31)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.block
(@_root_.List.toArray
@_root_.Air2Lean.Inst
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
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.Air2Lean.Op.loop
(@_root_.List.toArray
@_root_.Air2Lean.Inst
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
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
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
(nat_lit 34)
(@_root_.instOfNatNat
(nat_lit 34)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.block
(@_root_.List.toArray
@_root_.Air2Lean.Inst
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
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
(@_root_.Air2Lean.Op.bitcast
@_root_.Bool.false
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
(nat_lit 36)
(@_root_.instOfNatNat
(nat_lit 36)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12)))
(@_root_.Air2Lean.Op.cmp
@_root_.Air2Lean.CmpOp.lt
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 35)
(@_root_.instOfNatNat
(nat_lit 35))))
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 4)
(@_root_.instOfNat
(nat_lit 4))))))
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
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.Air2Lean.Op.condBr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 36)
(@_root_.instOfNatNat
(nat_lit 36))))
(@_root_.List.toArray
@_root_.Air2Lean.Inst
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
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18)))
(@_root_.Air2Lean.Op.elemPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 25)
(@_root_.instOfNatNat
(nat_lit 25))))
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
(nat_lit 123)
(@_root_.instOfNatNat
(nat_lit 123)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"h")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 38)
(@_root_.instOfNatNat
(nat_lit 38)))))))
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
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13)))
(@_root_.Air2Lean.Op.elemPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))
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
(nat_lit 124)
(@_root_.instOfNatNat
(nat_lit 124)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"c")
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
(nat_lit 125)
(@_root_.instOfNatNat
(nat_lit 125)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 40)
(@_root_.instOfNatNat
(nat_lit 40)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19)))
(@_root_.Air2Lean.Op.aggregateInit
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 39)
(@_root_.instOfNatNat
(nat_lit 39))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 126)
(@_root_.instOfNatNat
(nat_lit 126)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 41)
(@_root_.instOfNatNat
(nat_lit 41)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 20)
(@_root_.instOfNatNat
(nat_lit 20)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"Thread.spawn__anon_0e83ec0d980d"
@_root_.Bool.false
(@_root_.Option.some
@_root_.String
"threads.bump"))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.agg
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 22)
(@_root_.instOfNatNat
(nat_lit 22)))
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
(nat_lit 23)
(@_root_.instOfNatNat
(nat_lit 23))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 40)
(@_root_.instOfNatNat
(nat_lit 40))))
(@_root_.List.nil
@_root_.Air2Lean.Val))))))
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
(nat_lit 24)
(@_root_.instOfNatNat
(nat_lit 24)))
(@_root_.Air2Lean.Op.try
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 41)
(@_root_.instOfNatNat
(nat_lit 41))))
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
(nat_lit 25)
(@_root_.instOfNatNat
(nat_lit 25)))
(@_root_.Air2Lean.Op.errCode
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 41)
(@_root_.instOfNatNat
(nat_lit 41))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 127)
(@_root_.instOfNatNat
(nat_lit 127)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 44)
(@_root_.instOfNatNat
(nat_lit 44)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
@_root_.Air2Lean.Op.alloc)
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 44)
(@_root_.instOfNatNat
(nat_lit 44))))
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
(nat_lit 128)
(@_root_.instOfNatNat
(nat_lit 128)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 46)
(@_root_.instOfNatNat
(nat_lit 46)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.Air2Lean.Op.load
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
(nat_lit 129)
(@_root_.instOfNatNat
(nat_lit 129)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 47)
(@_root_.instOfNatNat
(nat_lit 47)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 26)
(@_root_.instOfNatNat
(nat_lit 26)))
(@_root_.Air2Lean.Op.bitcast
@_root_.Bool.false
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
(nat_lit 48)
(@_root_.instOfNatNat
(nat_lit 48)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 26)
(@_root_.instOfNatNat
(nat_lit 26)))
(@_root_.Air2Lean.Op.ptrAdd
@_root_.Bool.false
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 47)
(@_root_.instOfNatNat
(nat_lit 47))))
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
(nat_lit 49)
(@_root_.instOfNatNat
(nat_lit 49)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.Air2Lean.Op.arith
@_root_.Air2Lean.ArithOp.sub
@_root_.Air2Lean.Mode.unchecked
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
(nat_lit 0)
(@_root_.instOfNat
(nat_lit 0))))))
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
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12)))
(@_root_.Air2Lean.Op.cmp
@_root_.Air2Lean.CmpOp.le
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
(nat_lit 4)
(@_root_.instOfNat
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.Air2Lean.Op.condBr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 50)
(@_root_.instOfNatNat
(nat_lit 50))))
(@_root_.List.toArray
@_root_.Air2Lean.Inst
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
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 51)
(@_root_.instOfNatNat
(nat_lit 51)))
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
(nat_lit 54)
(@_root_.instOfNatNat
(nat_lit 54)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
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
(nat_lit 4)
(@_root_.instOfNat
(nat_lit 4))))
(@_root_.List.nil
@_root_.Air2Lean.Val))))))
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
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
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
(nat_lit 56)
(@_root_.instOfNatNat
(nat_lit 56)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 28)
(@_root_.instOfNatNat
(nat_lit 28)))
(@_root_.Air2Lean.Op.slice
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 48)
(@_root_.instOfNatNat
(nat_lit 48))))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 49)
(@_root_.instOfNatNat
(nat_lit 49))))))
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
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.Air2Lean.Op.sliceLen
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 56)
(@_root_.instOfNatNat
(nat_lit 56))))))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.block
(@_root_.List.toArray
@_root_.Air2Lean.Inst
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
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.Air2Lean.Op.loop
(@_root_.List.toArray
@_root_.Air2Lean.Inst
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
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.Air2Lean.Op.load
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
(nat_lit 61)
(@_root_.instOfNatNat
(nat_lit 61)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.block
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
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
(@_root_.Air2Lean.Op.bitcast
@_root_.Bool.false
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 60)
(@_root_.instOfNatNat
(nat_lit 60))))))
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
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
(@_root_.Air2Lean.Op.bitcast
@_root_.Bool.false
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 57)
(@_root_.instOfNatNat
(nat_lit 57))))))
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
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12)))
(@_root_.Air2Lean.Op.cmp
@_root_.Air2Lean.CmpOp.lt
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 62)
(@_root_.instOfNatNat
(nat_lit 62))))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 63)
(@_root_.instOfNatNat
(nat_lit 63))))))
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
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.Air2Lean.Op.condBr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 64)
(@_root_.instOfNatNat
(nat_lit 64))))
(@_root_.List.toArray
@_root_.Air2Lean.Inst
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
(nat_lit 24)
(@_root_.instOfNatNat
(nat_lit 24)))
(@_root_.Air2Lean.Op.sliceElemVal
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 56)
(@_root_.instOfNatNat
(nat_lit 56))))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 60)
(@_root_.instOfNatNat
(nat_lit 60))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 130)
(@_root_.instOfNatNat
(nat_lit 130)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"h")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 66)
(@_root_.instOfNatNat
(nat_lit 66)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 131)
(@_root_.instOfNatNat
(nat_lit 131)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 132)
(@_root_.instOfNatNat
(nat_lit 132)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 67)
(@_root_.instOfNatNat
(nat_lit 67)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 66)
(@_root_.instOfNatNat
(nat_lit 66))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 133)
(@_root_.instOfNatNat
(nat_lit 133)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 134)
(@_root_.instOfNatNat
(nat_lit 134)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 68)
(@_root_.instOfNatNat
(nat_lit 68)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 61)
(@_root_.instOfNatNat
(nat_lit 61)))
@_root_.Air2Lean.Val.void))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))))))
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
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 58)
(@_root_.instOfNatNat
(nat_lit 58)))
@_root_.Air2Lean.Val.void))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))))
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
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.Air2Lean.Op.arith
@_root_.Air2Lean.ArithOp.add
@_root_.Air2Lean.Mode.unchecked
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 60)
(@_root_.instOfNatNat
(nat_lit 60))))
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
(nat_lit 71)
(@_root_.instOfNatNat
(nat_lit 71)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 44)
(@_root_.instOfNatNat
(nat_lit 44))))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 70)
(@_root_.instOfNatNat
(nat_lit 70))))))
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
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.Air2Lean.Op.repeat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 59)
(@_root_.instOfNatNat
(nat_lit 59)))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 135)
(@_root_.instOfNatNat
(nat_lit 135)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 73)
(@_root_.instOfNatNat
(nat_lit 73)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 31)
(@_root_.instOfNatNat
(nat_lit 31)))
(@_root_.Air2Lean.Op.bitcast
@_root_.Bool.false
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
(nat_lit 74)
(@_root_.instOfNatNat
(nat_lit 74)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.wrapErr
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
(nat_lit 75)
(@_root_.instOfNatNat
(nat_lit 75)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 74)
(@_root_.instOfNatNat
(nat_lit 74))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))))))))))))))))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 38)
(@_root_.instOfNatNat
(nat_lit 38))))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 42)
(@_root_.instOfNatNat
(nat_lit 42))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 136)
(@_root_.instOfNatNat
(nat_lit 136)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 77)
(@_root_.instOfNatNat
(nat_lit 77)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.Air2Lean.Op.load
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
(nat_lit 137)
(@_root_.instOfNatNat
(nat_lit 137)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 78)
(@_root_.instOfNatNat
(nat_lit 78)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.Air2Lean.Op.arith
@_root_.Air2Lean.ArithOp.add
@_root_.Air2Lean.Mode.checked
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 77)
(@_root_.instOfNatNat
(nat_lit 77))))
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
(nat_lit 79)
(@_root_.instOfNatNat
(nat_lit 79)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 27)
(@_root_.instOfNatNat
(nat_lit 27))))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 78)
(@_root_.instOfNatNat
(nat_lit 78))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 138)
(@_root_.instOfNatNat
(nat_lit 138)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 139)
(@_root_.instOfNatNat
(nat_lit 139)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 80)
(@_root_.instOfNatNat
(nat_lit 80)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 34)
(@_root_.instOfNatNat
(nat_lit 34)))
@_root_.Air2Lean.Val.void))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Inst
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
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 31)
(@_root_.instOfNatNat
(nat_lit 31)))
@_root_.Air2Lean.Val.void))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))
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
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.Air2Lean.Op.arith
@_root_.Air2Lean.ArithOp.add
@_root_.Air2Lean.Mode.unchecked
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 33)
(@_root_.instOfNatNat
(nat_lit 33))))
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
(nat_lit 83)
(@_root_.instOfNatNat
(nat_lit 83)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 29)
(@_root_.instOfNatNat
(nat_lit 29))))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 82)
(@_root_.instOfNatNat
(nat_lit 82))))))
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
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.Air2Lean.Op.repeat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 32)
(@_root_.instOfNatNat
(nat_lit 32)))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))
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
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
@_root_.Air2Lean.Op.alloc)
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 85)
(@_root_.instOfNatNat
(nat_lit 85))))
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
(nat_lit 140)
(@_root_.instOfNatNat
(nat_lit 140)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 87)
(@_root_.instOfNatNat
(nat_lit 87)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.block
(@_root_.List.toArray
@_root_.Air2Lean.Inst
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
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.Air2Lean.Op.loop
(@_root_.List.toArray
@_root_.Air2Lean.Inst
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
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.Air2Lean.Op.load
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 85)
(@_root_.instOfNatNat
(nat_lit 85))))))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.block
(@_root_.List.toArray
@_root_.Air2Lean.Inst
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
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
(@_root_.Air2Lean.Op.bitcast
@_root_.Bool.false
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 89)
(@_root_.instOfNatNat
(nat_lit 89))))))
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
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12)))
(@_root_.Air2Lean.Op.cmp
@_root_.Air2Lean.CmpOp.lt
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 91)
(@_root_.instOfNatNat
(nat_lit 91))))
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 4)
(@_root_.instOfNat
(nat_lit 4))))))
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
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.Air2Lean.Op.condBr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 92)
(@_root_.instOfNatNat
(nat_lit 92))))
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 141)
(@_root_.instOfNatNat
(nat_lit 141)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 94)
(@_root_.instOfNatNat
(nat_lit 94)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 24)
(@_root_.instOfNatNat
(nat_lit 24)))
(@_root_.Air2Lean.Op.ptrElemVal
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 25)
(@_root_.instOfNatNat
(nat_lit 25))))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 89)
(@_root_.instOfNatNat
(nat_lit 89))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 142)
(@_root_.instOfNatNat
(nat_lit 142)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 95)
(@_root_.instOfNatNat
(nat_lit 95)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 94)
(@_root_.instOfNatNat
(nat_lit 94))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 143)
(@_root_.instOfNatNat
(nat_lit 143)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 144)
(@_root_.instOfNatNat
(nat_lit 144)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 96)
(@_root_.instOfNatNat
(nat_lit 96)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 90)
(@_root_.instOfNatNat
(nat_lit 90)))
@_root_.Air2Lean.Val.void))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Inst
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
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 87)
(@_root_.instOfNatNat
(nat_lit 87)))
@_root_.Air2Lean.Val.void))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))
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
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.Air2Lean.Op.arith
@_root_.Air2Lean.ArithOp.add
@_root_.Air2Lean.Mode.unchecked
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 89)
(@_root_.instOfNatNat
(nat_lit 89))))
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
(nat_lit 99)
(@_root_.instOfNatNat
(nat_lit 99)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 85)
(@_root_.instOfNatNat
(nat_lit 85))))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 98)
(@_root_.instOfNatNat
(nat_lit 98))))))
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
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.Air2Lean.Op.repeat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 88)
(@_root_.instOfNatNat
(nat_lit 88)))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 145)
(@_root_.instOfNatNat
(nat_lit 145)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 101)
(@_root_.instOfNatNat
(nat_lit 101)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 34)
(@_root_.instOfNatNat
(nat_lit 34)))
(@_root_.Air2Lean.Op.bitcast
@_root_.Bool.false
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
(nat_lit 146)
(@_root_.instOfNatNat
(nat_lit 146)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 102)
(@_root_.instOfNatNat
(nat_lit 102)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.block
(@_root_.List.toArray
@_root_.Air2Lean.Inst
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 147)
(@_root_.instOfNatNat
(nat_lit 147)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"self")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 101)
(@_root_.instOfNatNat
(nat_lit 101)))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 148)
(@_root_.instOfNatNat
(nat_lit 148)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"order")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.enumTag
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 35)
(@_root_.instOfNatNat
(nat_lit 35)))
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
(nat_lit 149)
(@_root_.instOfNatNat
(nat_lit 149)))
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
(nat_lit 103)
(@_root_.instOfNatNat
(nat_lit 103)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 38)
(@_root_.instOfNatNat
(nat_lit 38)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 101)
(@_root_.instOfNatNat
(nat_lit 101))))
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
(nat_lit 104)
(@_root_.instOfNatNat
(nat_lit 104)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.atomicLoad
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 103)
(@_root_.instOfNatNat
(nat_lit 103))))
@_root_.Air2Lean.AtomicOrder.seqCst))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 150)
(@_root_.instOfNatNat
(nat_lit 150)))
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
(nat_lit 105)
(@_root_.instOfNatNat
(nat_lit 105)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 102)
(@_root_.instOfNatNat
(nat_lit 102)))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 104)
(@_root_.instOfNatNat
(nat_lit 104))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))))
(@_root_.List.cons
@_root_.Air2Lean.Inst
(@_root_.Air2Lean.Inst.mk
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 151)
(@_root_.instOfNatNat
(nat_lit 151)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 106)
(@_root_.instOfNatNat
(nat_lit 106)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.wrapErrPayload
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 102)
(@_root_.instOfNatNat
(nat_lit 102))))))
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
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 106)
(@_root_.instOfNatNat
(nat_lit 106))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))))))))))))))))))))))))))))))))))))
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
(@_root_.Air2Lean.Ty.errorUnion
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 31)
(@_root_.instOfNatNat
(nat_lit 31)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
shared_8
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.array
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 39)
(@_root_.instOfNatNat
(nat_lit 39)))
@_root_.Bool.false)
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
(@_root_.Air2Lean.Ty.int
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 64)
(@_root_.instOfNatNat
(nat_lit 64))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.noreturn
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
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 39)
(@_root_.instOfNatNat
(nat_lit 39))))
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
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.array
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 24)
(@_root_.instOfNatNat
(nat_lit 24)))
@_root_.Bool.false)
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
(@_root_.Air2Lean.Ty.tuple
(@_root_.List.toArray
@_root_.Nat
(@_root_.List.cons
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13)))
(@_root_.List.nil
@_root_.Nat))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.errorUnion
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 25)
(@_root_.instOfNatNat
(nat_lit 25)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 24)
(@_root_.instOfNatNat
(nat_lit 24))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn (Thread.SpawnConfig, struct { *threads.CounterCtx }) error{LockedMemoryLimitExceeded,OutOfMemory,SystemResources,ThreadQuotaExceeded,Unexpected}!Thread")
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
(nat_lit 23)
(@_root_.instOfNatNat
(nat_lit 23))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat))))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.optional
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 40)
(@_root_.instOfNatNat
(nat_lit 40))))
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
(@_root_.Air2Lean.Ty.ptr
"many"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 24)
(@_root_.instOfNatNat
(nat_lit 24))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn (usize, usize) noreturn")
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"slice"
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
(@_root_.Air2Lean.Ty.other
"fn (Thread) void")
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
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18))))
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
(nat_lit 42)
(@_root_.instOfNatNat
(nat_lit 42)))
@_root_.Bool.true
shared_9)
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 34)
(@_root_.instOfNatNat
(nat_lit 34))))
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
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.struct
"threads.CounterCtx"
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
"counter"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3))))
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"n"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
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
"vtable"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 44)
(@_root_.instOfNatNat
(nat_lit 44))))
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
(nat_lit 45)
(@_root_.instOfNatNat
(nat_lit 45))))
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
(nat_lit 46)
(@_root_.instOfNatNat
(nat_lit 46))))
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
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 48)
(@_root_.instOfNatNat
(nat_lit 48))))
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
(nat_lit 49)
(@_root_.instOfNatNat
(nat_lit 49))))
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
(nat_lit 50)
(@_root_.instOfNatNat
(nat_lit 50))))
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
(nat_lit 51)
(@_root_.instOfNatNat
(nat_lit 51))))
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
(nat_lit 52)
(@_root_.instOfNatNat
(nat_lit 52))))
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
(nat_lit 53)
(@_root_.instOfNatNat
(nat_lit 53))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 54)
(@_root_.instOfNatNat
(nat_lit 54))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 55)
(@_root_.instOfNatNat
(nat_lit 55))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 56)
(@_root_.instOfNatNat
(nat_lit 56))))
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
@_root_.Air2Lean.Ty)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Layout
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_2
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_13
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_4
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_3
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_6
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
(@_root_.Air2Lean.Layout.mk
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 64)
(@_root_.instOfNatNat
(nat_lit 64))))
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_17
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_6
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_17
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_14
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_15
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_6
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_16
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_18
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_14
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_19
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_6
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_6
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_19
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_12
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_12
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_14
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_20
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_20
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_6
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_21
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_6
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_17
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_17
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_17
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_17
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_6
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_6
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_6
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_6
(@_root_.List.nil
@_root_.Air2Lean.Layout)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Global
(@_root_.List.nil
@_root_.Air2Lean.Global))
(@_root_.List.toArray
@_root_.Air2Lean.Identity.Record
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"threads.parallelCounter"
(@_root_.Option.some
@_root_.String
"root")
"threads.parallelCounter"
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
"threads.CounterCtx"
(@_root_.Option.some
@_root_.String
"root")
"threads.CounterCtx"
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
"Thread.spawn__anon_0e83ec0d980d"
(@_root_.Option.some
@_root_.String
"std")
"Thread.spawn__anon_0e83ec0d980d"
(@_root_.Option.some
@_root_.String
"0e83ec0d980dfa6a2e9df05dd61704f0cf37ffc49968864c2c4f1c386bf25798"))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"threads.bump"
(@_root_.Option.some
@_root_.String
"root")
"threads.bump"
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
@_root_.Air2Lean.Identity.Record))))))))))))))))))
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
shared_7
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
"threads.race"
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
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.List.nil
@_root_.Nat))))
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.arg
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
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
(nat_lit 35)
(@_root_.instOfNatNat
(nat_lit 35)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
@_root_.Air2Lean.Op.alloc)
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))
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
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5))))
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))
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
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 37)
(@_root_.instOfNatNat
(nat_lit 37)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"c1")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))))))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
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
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9))))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10))))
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
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9))))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"c2")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))))))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.Air2Lean.Op.aggregateInit
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"Thread.spawn__anon_38b097f79758"
@_root_.Bool.false
(@_root_.Option.some
@_root_.String
"threads.writeFlag"))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.agg
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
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
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14))))
(@_root_.List.nil
@_root_.Air2Lean.Val))))))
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
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12)))
(@_root_.Air2Lean.Op.try
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15))))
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
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13)))
(@_root_.Air2Lean.Op.errCode
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15))))))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14)))
(@_root_.Air2Lean.Op.bitcast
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.wrapErr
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
(nat_lit 20)
(@_root_.instOfNatNat
(nat_lit 20)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"h1")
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
(nat_lit 44)
(@_root_.instOfNatNat
(nat_lit 44)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 21)
(@_root_.instOfNatNat
(nat_lit 21)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.Air2Lean.Op.aggregateInit
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 22)
(@_root_.instOfNatNat
(nat_lit 22)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"Thread.spawn__anon_38b097f79758"
@_root_.Bool.false
(@_root_.Option.some
@_root_.String
"threads.writeFlag"))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.agg
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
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
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11))))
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
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12)))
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
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13)))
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
(nat_lit 46)
(@_root_.instOfNatNat
(nat_lit 46)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 47)
(@_root_.instOfNatNat
(nat_lit 47)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 25)
(@_root_.instOfNatNat
(nat_lit 25)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 48)
(@_root_.instOfNatNat
(nat_lit 48)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 26)
(@_root_.instOfNatNat
(nat_lit 26)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14)))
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
(nat_lit 27)
(@_root_.instOfNatNat
(nat_lit 27)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.wrapErr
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
(nat_lit 28)
(@_root_.instOfNatNat
(nat_lit 28)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 27)
(@_root_.instOfNatNat
(nat_lit 27))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))))))))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"h2")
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
(nat_lit 50)
(@_root_.instOfNatNat
(nat_lit 50)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 51)
(@_root_.instOfNatNat
(nat_lit 51)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 52)
(@_root_.instOfNatNat
(nat_lit 52)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 53)
(@_root_.instOfNatNat
(nat_lit 53)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 30)
(@_root_.instOfNatNat
(nat_lit 30)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 54)
(@_root_.instOfNatNat
(nat_lit 54)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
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
(nat_lit 55)
(@_root_.instOfNatNat
(nat_lit 55)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(@_root_.Air2Lean.Op.wrapErrPayload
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
(nat_lit 33)
(@_root_.instOfNatNat
(nat_lit 33)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 32)
(@_root_.instOfNatNat
(nat_lit 32))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))))))))))))))))))))))))))))))))))))))
shared_23
shared_24
(@_root_.List.toArray
@_root_.Air2Lean.Global
(@_root_.List.nil
@_root_.Air2Lean.Global))
(@_root_.List.toArray
@_root_.Air2Lean.Identity.Record
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"threads.race"
(@_root_.Option.some
@_root_.String
"root")
"threads.race"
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
"threads.RaceCtx"
(@_root_.Option.some
@_root_.String
"root")
"threads.RaceCtx"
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
"Thread.spawn__anon_38b097f79758"
(@_root_.Option.some
@_root_.String
"std")
"Thread.spawn__anon_38b097f79758"
(@_root_.Option.some
@_root_.String
"38b097f797581ae5bb91291b900276e243528d002da5ffd399a1d807cdd9651f"))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"threads.writeFlag"
(@_root_.Option.some
@_root_.String
"root")
"threads.writeFlag"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"Thread.spawn__anon_38b097f79758"
(@_root_.Option.some
@_root_.String
"std")
"Thread.spawn__anon_38b097f79758"
(@_root_.Option.some
@_root_.String
"38b097f797581ae5bb91291b900276e243528d002da5ffd399a1d807cdd9651f"))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"threads.writeFlag"
(@_root_.Option.some
@_root_.String
"root")
"threads.writeFlag"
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
@_root_.Air2Lean.Identity.Record)))))))))))))))))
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
shared_7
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
"threads.swapFlag"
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
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.load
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.block
(@_root_.List.toArray
@_root_.Air2Lean.Inst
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
"operand")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))))))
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
"order")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.enumTag
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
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
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17)))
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
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.atomicRmw
@_root_.Air2Lean.RmwOp.xchg
@_root_.Air2Lean.AtomicOrder.seqCst
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))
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
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))))))))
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
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.Air2Lean.Op.ret
@_root_.Air2Lean.Val.void))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))))))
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
shared_9)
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
@_root_.Air2Lean.Ty.noreturn
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.struct
"threads.SwapCtx"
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
"flag"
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
"val"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7))))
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7))))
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
(@_root_.List.nil
@_root_.Air2Lean.Ty))))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Layout
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_4
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_2
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_6
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_12
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_3
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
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
"threads.swapFlag"
(@_root_.Option.some
@_root_.String
"root")
"threads.swapFlag"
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
"threads.SwapCtx"
(@_root_.Option.some
@_root_.String
"root")
"threads.SwapCtx"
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
shared_7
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
"threads.writeFlag"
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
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
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))))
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
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.Air2Lean.Op.load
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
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
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.ret
@_root_.Air2Lean.Val.void))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Ty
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
@_root_.Air2Lean.Ty.noreturn
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.struct
"threads.RaceCtx"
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
"flag"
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
"val"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat))))))
(@_root_.List.nil
@_root_.Air2Lean.Ty)))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Layout
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_4
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_2
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_6
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_12
(@_root_.List.nil
@_root_.Air2Lean.Layout)))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Global
(@_root_.List.nil
@_root_.Air2Lean.Global))
(@_root_.List.toArray
@_root_.Air2Lean.Identity.Record
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"threads.writeFlag"
(@_root_.Option.some
@_root_.String
"root")
"threads.writeFlag"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"threads.RaceCtx"
(@_root_.Option.some
@_root_.String
"root")
"threads.RaceCtx"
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
shared_7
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
"threads.xchgRace"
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
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.List.nil
@_root_.Nat))))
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.arg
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
(nat_lit 39)
(@_root_.instOfNatNat
(nat_lit 39)))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 40)
(@_root_.instOfNatNat
(nat_lit 40)))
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3))))))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 42)
(@_root_.instOfNatNat
(nat_lit 42)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"c1")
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
(nat_lit 44)
(@_root_.instOfNatNat
(nat_lit 44)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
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
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"c2")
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
(nat_lit 46)
(@_root_.instOfNatNat
(nat_lit 46)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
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
(nat_lit 47)
(@_root_.instOfNatNat
(nat_lit 47)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"Thread.spawn__anon_5f7c1be7b058"
@_root_.Bool.false
(@_root_.Option.some
@_root_.String
"threads.swapFlag"))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.agg
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12)))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13)))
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
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15))))
(@_root_.List.nil
@_root_.Air2Lean.Val))))))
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
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15)))
(@_root_.Air2Lean.Op.try
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
(@_root_.List.toArray
@_root_.Air2Lean.Inst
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
(@_root_.Air2Lean.Op.errCode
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
(nat_lit 48)
(@_root_.instOfNatNat
(nat_lit 48)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17)))
(@_root_.Air2Lean.Op.bitcast
@_root_.Bool.false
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
(nat_lit 20)
(@_root_.instOfNatNat
(nat_lit 20)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.wrapErr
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
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 20)
(@_root_.instOfNatNat
(nat_lit 20))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"h1")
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 22)
(@_root_.instOfNatNat
(nat_lit 22)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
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
(nat_lit 51)
(@_root_.instOfNatNat
(nat_lit 51)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 23)
(@_root_.instOfNatNat
(nat_lit 23)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"Thread.spawn__anon_5f7c1be7b058"
@_root_.Bool.false
(@_root_.Option.some
@_root_.String
"threads.swapFlag"))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.agg
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12)))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13)))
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
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 22)
(@_root_.instOfNatNat
(nat_lit 22))))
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
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15)))
(@_root_.Air2Lean.Op.try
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16)))
(@_root_.Air2Lean.Op.errCode
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 23)
(@_root_.instOfNatNat
(nat_lit 23))))))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 53)
(@_root_.instOfNatNat
(nat_lit 53)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 26)
(@_root_.instOfNatNat
(nat_lit 26)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 54)
(@_root_.instOfNatNat
(nat_lit 54)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17)))
(@_root_.Air2Lean.Op.bitcast
@_root_.Bool.false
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
(nat_lit 28)
(@_root_.instOfNatNat
(nat_lit 28)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.wrapErr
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
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 28)
(@_root_.instOfNatNat
(nat_lit 28))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))))))))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"h2")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 24)
(@_root_.instOfNatNat
(nat_lit 24)))))))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 57)
(@_root_.instOfNatNat
(nat_lit 57)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 30)
(@_root_.instOfNatNat
(nat_lit 30)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 58)
(@_root_.instOfNatNat
(nat_lit 58)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 59)
(@_root_.instOfNatNat
(nat_lit 59)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 24)
(@_root_.instOfNatNat
(nat_lit 24))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 61)
(@_root_.instOfNatNat
(nat_lit 61)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 33)
(@_root_.instOfNatNat
(nat_lit 33)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.block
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"self")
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
(nat_lit 63)
(@_root_.instOfNatNat
(nat_lit 63)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 5)
(@_root_.instOfNat
(nat_lit 5)))))))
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
(nat_lit 34)
(@_root_.instOfNatNat
(nat_lit 34)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 26)
(@_root_.instOfNatNat
(nat_lit 26)))
(@_root_.Air2Lean.Op.fieldPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 32)
(@_root_.instOfNatNat
(nat_lit 32))))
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
(nat_lit 35)
(@_root_.instOfNatNat
(nat_lit 35)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.atomicLoad
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 34)
(@_root_.instOfNatNat
(nat_lit 34))))
@_root_.Air2Lean.AtomicOrder.seqCst))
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
(nat_lit 36)
(@_root_.instOfNatNat
(nat_lit 36)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 33)
(@_root_.instOfNatNat
(nat_lit 33)))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 35)
(@_root_.instOfNatNat
(nat_lit 35))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 37)
(@_root_.instOfNatNat
(nat_lit 37)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.wrapErrPayload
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
(nat_lit 38)
(@_root_.instOfNatNat
(nat_lit 38)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 37)
(@_root_.instOfNatNat
(nat_lit 37))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))))))))))))))))))))))))))))))))))))))))))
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
(@_root_.Air2Lean.Ty.errorUnion
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
shared_8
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
(nat_lit 27)
(@_root_.instOfNatNat
(nat_lit 27))))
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn (Thread.SpawnConfig, struct { *threads.SwapCtx }) error{LockedMemoryLimitExceeded,OutOfMemory,SystemResources,ThreadQuotaExceeded,Unexpected}!Thread")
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
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13))))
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
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14))))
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
(nat_lit 28)
(@_root_.instOfNatNat
(nat_lit 28))))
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
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15))))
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
(nat_lit 30)
(@_root_.instOfNatNat
(nat_lit 30)))
@_root_.Bool.true
shared_9)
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
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.struct
"threads.SwapCtx"
"auto"
shared_22)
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
(nat_lit 31)
(@_root_.instOfNatNat
(nat_lit 31))))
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
(nat_lit 32)
(@_root_.instOfNatNat
(nat_lit 32))))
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
(nat_lit 33)
(@_root_.instOfNatNat
(nat_lit 33))))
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
(nat_lit 34)
(@_root_.instOfNatNat
(nat_lit 34))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 35)
(@_root_.instOfNatNat
(nat_lit 35))))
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
"resize"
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
"remap"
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
"free"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 40)
(@_root_.instOfNatNat
(nat_lit 40))))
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
@_root_.Air2Lean.Ty)))))))))))))))))))))))))))))))))))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Layout
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_2
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_13
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_4
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_3
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_6
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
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
shared_6
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_16
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_17
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_18
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_14
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_19
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_19
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_6
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_6
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_5
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_12
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_12
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_14
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_11
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_20
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_10
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_20
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_6
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_21
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_6
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_17
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_17
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_17
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_17
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_6
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_6
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_6
(@_root_.List.cons
@_root_.Air2Lean.Layout
shared_6
(@_root_.List.nil
@_root_.Air2Lean.Layout)))))))))))))))))))))))))))))))))))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Global
(@_root_.List.nil
@_root_.Air2Lean.Global))
(@_root_.List.toArray
@_root_.Air2Lean.Identity.Record
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"threads.xchgRace"
(@_root_.Option.some
@_root_.String
"root")
"threads.xchgRace"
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
"threads.SwapCtx"
(@_root_.Option.some
@_root_.String
"root")
"threads.SwapCtx"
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
"Thread.spawn__anon_5f7c1be7b058"
(@_root_.Option.some
@_root_.String
"std")
"Thread.spawn__anon_5f7c1be7b058"
(@_root_.Option.some
@_root_.String
"5f7c1be7b058645bb8febbb1cc51e1183d93d1569eb6dc6eff1104d247b88cbf"))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"threads.swapFlag"
(@_root_.Option.some
@_root_.String
"root")
"threads.swapFlag"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"Thread.spawn__anon_5f7c1be7b058"
(@_root_.Option.some
@_root_.String
"std")
"Thread.spawn__anon_5f7c1be7b058"
(@_root_.Option.some
@_root_.String
"5f7c1be7b058645bb8febbb1cc51e1183d93d1569eb6dc6eff1104d247b88cbf"))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"threads.swapFlag"
(@_root_.Option.some
@_root_.String
"root")
"threads.swapFlag"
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
shared_7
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
  [140046286618558749098089793, 33076871484843315793483357120, 36643044791163843613530352857, 9166876777974424836411149027116, 144296870171979440415355736545520072526, 147104693888833017832277019498033963358, 165496541240846347892155258412582476685, 37084366857151542996992276383710214350517, 37805906328522954837094530496870214506191, 47677775540697347230699057886132226143002727020409035, 12042856141003157003170097054548238634235132182137140061, 99714482838142458044069873536267433347868253075445765082800804135693126497, 113624558803748427481916582654003107416898747483825461774432286678827032826, 113624764493760561392125910870942465619587127037309171821679732734130979198, 200973063848050307722745448941153419896346021987421729186200592594708213752, 59930405749374815026552815664647325017999195887341558528052990226890579348229, 6199957048817306120353294712975058044451404407761006981716159337152272210592062576905323022092485624645938320637927528064183367381]

theorem policies_row_0 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_0
    ⟨15, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_1 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_1
    ⟨9, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_2 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_2
    ⟨2, true, true, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_3 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_3
    ⟨3, true, true, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_4 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_4
    ⟨7, true, true, false, false, [15, 9, 11, 11, 0, 0, 0], [3, 3], [15, 9, 11, 3, 11, 3, 0, 0, 0]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_5 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_5
    ⟨6, true, true, false, false, [13, 13, 0, 0, 0], [8, 8], [13, 8, 13, 8, 0, 0, 0]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_6 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_6
    ⟨10, true, true, false, false, [9, 14, 0, 0], [2], [9, 14, 2, 16, 0, 0]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_7 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_7
    ⟨1, true, true, false, false, [13, 13, 0, 0, 0], [8, 8], [13, 8, 13, 8, 0, 0, 0]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_8 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_8
    ⟨5, true, true, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_9 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_9
    ⟨8, true, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_10 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_10
    ⟨4, true, true, false, false, [9, 12, 12, 0, 0, 0], [5, 5], [9, 12, 5, 12, 5, 0, 0, 0]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

/-- The rows of the functions of `program`. -/
def policies_rows : List _root_.Air2Lean.Eval.Fn :=
  [⟨15, false, false, false, false, [], [], []⟩,
    ⟨9, false, false, false, false, [], [], []⟩,
    ⟨2, true, true, false, false, [], [], []⟩,
    ⟨3, true, true, false, false, [], [], []⟩,
    ⟨7, true, true, false, false, [15, 9, 11, 11, 0, 0, 0], [3, 3], [15, 9, 11, 3, 11, 3, 0, 0, 0]⟩,
    ⟨6, true, true, false, false, [13, 13, 0, 0, 0], [8, 8], [13, 8, 13, 8, 0, 0, 0]⟩,
    ⟨10, true, true, false, false, [9, 14, 0, 0], [2], [9, 14, 2, 16, 0, 0]⟩,
    ⟨1, true, true, false, false, [13, 13, 0, 0, 0], [8, 8], [13, 8, 13, 8, 0, 0, 0]⟩,
    ⟨5, true, true, false, false, [], [], []⟩,
    ⟨8, true, false, false, false, [], [], []⟩,
    ⟨4, true, true, false, false, [9, 12, 12, 0, 0, 0], [5, 5], [9, 12, 5, 12, 5, 0, 0, 0]⟩]

theorem policies_table : _root_.Air2Lean.Eval.policies policies_codes.length policies_rows [] [] =
    [⟨false, false, false⟩,
      ⟨false, false, false⟩,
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
    #[("atomic.Value(threads.Phase).init", { loop := false, entry := false, frame := false }),
      ("atomic.Value(u32).init", { loop := false, entry := false, frame := false }),
      ("threads.bump", { loop := true, entry := false, frame := false }),
      ("threads.claim", { loop := true, entry := false, frame := false }),
      ("threads.claimOnce", { loop := true, entry := false, frame := false }),
      ("threads.disjoint", { loop := true, entry := false, frame := false }),
      ("threads.parallelCounter", { loop := true, entry := false, frame := false }),
      ("threads.race", { loop := true, entry := false, frame := false }),
      ("threads.swapFlag", { loop := true, entry := false, frame := false }),
      ("threads.writeFlag", { loop := true, entry := false, frame := false }),
      ("threads.xchgRace", { loop := true, entry := false, frame := false })] :=
  _root_.Air2Lean.Eval.tickPolicies_of policies_order rfl policies_all
    (by decide +kernel) (by decide +kernel) rfl policies_table

/-- The decoded canonical AIR of `atomic.Value(threads.Phase).init` in the original program. -/
def air_atomic_Value_threads_Phase_init : _root_.Air2Lean.Func := source_0

theorem lookup_atomic_Value_threads_Phase_init : program.lookup "atomic.Value(threads.Phase).init" = some air_atomic_Value_threads_Phase_init :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 0 rfl rfl
theorem tick_atomic_Value_threads_Phase_init : program.tickPolicy "atomic.Value(threads.Phase).init" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 0 rfl
theorem policy_atomic_Value_threads_Phase_init : program.ticked "atomic.Value(threads.Phase).init" = false := congrArg _root_.Air2Lean.TickPolicy.loop tick_atomic_Value_threads_Phase_init
theorem entry_atomic_Value_threads_Phase_init : program.entryTicked "atomic.Value(threads.Phase).init" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_atomic_Value_threads_Phase_init
theorem frame_atomic_Value_threads_Phase_init : program.framed "atomic.Value(threads.Phase).init" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_atomic_Value_threads_Phase_init

/-- The decoded canonical AIR of `atomic.Value(u32).init` in the original program. -/
def air_atomic_Value_u32_init : _root_.Air2Lean.Func := source_1

theorem lookup_atomic_Value_u32_init : program.lookup "atomic.Value(u32).init" = some air_atomic_Value_u32_init :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 1 rfl rfl
theorem tick_atomic_Value_u32_init : program.tickPolicy "atomic.Value(u32).init" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 1 rfl
theorem policy_atomic_Value_u32_init : program.ticked "atomic.Value(u32).init" = false := congrArg _root_.Air2Lean.TickPolicy.loop tick_atomic_Value_u32_init
theorem entry_atomic_Value_u32_init : program.entryTicked "atomic.Value(u32).init" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_atomic_Value_u32_init
theorem frame_atomic_Value_u32_init : program.framed "atomic.Value(u32).init" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_atomic_Value_u32_init

/-- The decoded canonical AIR of `threads.bump` in the original program. -/
def air_bump : _root_.Air2Lean.Func := source_2

theorem lookup_bump : program.lookup "threads.bump" = some air_bump :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 2 rfl rfl
theorem tick_bump : program.tickPolicy "threads.bump" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 2 rfl
theorem policy_bump : program.ticked "threads.bump" = true := congrArg _root_.Air2Lean.TickPolicy.loop tick_bump
theorem entry_bump : program.entryTicked "threads.bump" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_bump
theorem frame_bump : program.framed "threads.bump" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_bump

/-- The decoded canonical AIR of `threads.claim` in the original program. -/
def air_claim : _root_.Air2Lean.Func := source_3

theorem lookup_claim : program.lookup "threads.claim" = some air_claim :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 3 rfl rfl
theorem tick_claim : program.tickPolicy "threads.claim" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 3 rfl
theorem policy_claim : program.ticked "threads.claim" = true := congrArg _root_.Air2Lean.TickPolicy.loop tick_claim
theorem entry_claim : program.entryTicked "threads.claim" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_claim
theorem frame_claim : program.framed "threads.claim" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_claim

/-- The decoded canonical AIR of `threads.claimOnce` in the original program. -/
def air_claimOnce : _root_.Air2Lean.Func := source_4

theorem lookup_claimOnce : program.lookup "threads.claimOnce" = some air_claimOnce :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 4 rfl rfl
theorem tick_claimOnce : program.tickPolicy "threads.claimOnce" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 4 rfl
theorem policy_claimOnce : program.ticked "threads.claimOnce" = true := congrArg _root_.Air2Lean.TickPolicy.loop tick_claimOnce
theorem entry_claimOnce : program.entryTicked "threads.claimOnce" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_claimOnce
theorem frame_claimOnce : program.framed "threads.claimOnce" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_claimOnce

/-- The decoded canonical AIR of `threads.disjoint` in the original program. -/
def air_disjoint : _root_.Air2Lean.Func := source_5

theorem lookup_disjoint : program.lookup "threads.disjoint" = some air_disjoint :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 5 rfl rfl
theorem tick_disjoint : program.tickPolicy "threads.disjoint" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 5 rfl
theorem policy_disjoint : program.ticked "threads.disjoint" = true := congrArg _root_.Air2Lean.TickPolicy.loop tick_disjoint
theorem entry_disjoint : program.entryTicked "threads.disjoint" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_disjoint
theorem frame_disjoint : program.framed "threads.disjoint" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_disjoint

/-- The decoded canonical AIR of `threads.parallelCounter` in the original program. -/
def air_parallelCounter : _root_.Air2Lean.Func := source_6

theorem lookup_parallelCounter : program.lookup "threads.parallelCounter" = some air_parallelCounter :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 6 rfl rfl
theorem tick_parallelCounter : program.tickPolicy "threads.parallelCounter" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 6 rfl
theorem policy_parallelCounter : program.ticked "threads.parallelCounter" = true := congrArg _root_.Air2Lean.TickPolicy.loop tick_parallelCounter
theorem entry_parallelCounter : program.entryTicked "threads.parallelCounter" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_parallelCounter
theorem frame_parallelCounter : program.framed "threads.parallelCounter" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_parallelCounter

/-- The decoded canonical AIR of `threads.race` in the original program. -/
def air_race : _root_.Air2Lean.Func := source_7

theorem lookup_race : program.lookup "threads.race" = some air_race :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 7 rfl rfl
theorem tick_race : program.tickPolicy "threads.race" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 7 rfl
theorem policy_race : program.ticked "threads.race" = true := congrArg _root_.Air2Lean.TickPolicy.loop tick_race
theorem entry_race : program.entryTicked "threads.race" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_race
theorem frame_race : program.framed "threads.race" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_race

/-- The decoded canonical AIR of `threads.swapFlag` in the original program. -/
def air_swapFlag : _root_.Air2Lean.Func := source_8

theorem lookup_swapFlag : program.lookup "threads.swapFlag" = some air_swapFlag :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 8 rfl rfl
theorem tick_swapFlag : program.tickPolicy "threads.swapFlag" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 8 rfl
theorem policy_swapFlag : program.ticked "threads.swapFlag" = true := congrArg _root_.Air2Lean.TickPolicy.loop tick_swapFlag
theorem entry_swapFlag : program.entryTicked "threads.swapFlag" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_swapFlag
theorem frame_swapFlag : program.framed "threads.swapFlag" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_swapFlag

/-- The decoded canonical AIR of `threads.writeFlag` in the original program. -/
def air_writeFlag : _root_.Air2Lean.Func := source_9

theorem lookup_writeFlag : program.lookup "threads.writeFlag" = some air_writeFlag :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 9 rfl rfl
theorem tick_writeFlag : program.tickPolicy "threads.writeFlag" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 9 rfl
theorem policy_writeFlag : program.ticked "threads.writeFlag" = true := congrArg _root_.Air2Lean.TickPolicy.loop tick_writeFlag
theorem entry_writeFlag : program.entryTicked "threads.writeFlag" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_writeFlag
theorem frame_writeFlag : program.framed "threads.writeFlag" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_writeFlag

/-- The decoded canonical AIR of `threads.xchgRace` in the original program. -/
def air_xchgRace : _root_.Air2Lean.Func := source_10

theorem lookup_xchgRace : program.lookup "threads.xchgRace" = some air_xchgRace :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 10 rfl rfl
theorem tick_xchgRace : program.tickPolicy "threads.xchgRace" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 10 rfl
theorem policy_xchgRace : program.ticked "threads.xchgRace" = true := congrArg _root_.Air2Lean.TickPolicy.loop tick_xchgRace
theorem entry_xchgRace : program.entryTicked "threads.xchgRace" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_xchgRace
theorem frame_xchgRace : program.framed "threads.xchgRace" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_xchgRace

/-- The enum `threads.Phase`: its tag, and the value with a tag. -/
abbrev enum_threads'Phase : Type := Threads.Phase
def enum_threads'Phase.bits (v : enum_threads'Phase) : BitVec 32 := Threads.Phase.toBits v
def enum_threads'Phase.ofBits (x : BitVec 32) : enum_threads'Phase := (Threads.Phase.ofInt? (Zig.val false x)).getD default
theorem enum_threads'Phase.ofBits_bits (v : enum_threads'Phase) : enum_threads'Phase.ofBits (enum_threads'Phase.bits v) = v := by cases v <;> rfl
theorem enum_threads'Phase.inv {tag : TyId} {v : Value}
    (h : (valOk (.int false 32) v && valOk (.enum "threads.Phase" tag true #[("idle", (0 : Int)), ("busy", (1 : Int)), ("done", (2 : Int))]) v) = true) :
    v = .int false 32 (enum_threads'Phase.bits (enum_threads'Phase.ofBits (v.toBV 32))) := valOk_enum _ _ (by decide) h
theorem enum_threads'Phase.named (v : enum_threads'Phase) :
    Value.named #[("idle", (0 : Int)), ("busy", (1 : Int)), ("done", (2 : Int))] (.int false 32 (enum_threads'Phase.bits v)) = Threads.Phase.isNamed v := by rw [named_int]; cases v <;> rfl
theorem enum_threads'Phase.beq (a b : enum_threads'Phase) : (a == b) = (enum_threads'Phase.bits a == enum_threads'Phase.bits b) := beq_bits enum_threads'Phase.ofBits_bits a b
theorem enum_threads'Phase.bne (a b : enum_threads'Phase) : (a != b) = (enum_threads'Phase.bits a != enum_threads'Phase.bits b) := congrArg not (enum_threads'Phase.beq a b)
theorem enum_threads'Phase.toBits (v : enum_threads'Phase) : Threads.Phase.toBits v = enum_threads'Phase.bits v := rfl
theorem enum_threads'Phase.ofTags :
    enum_threads'Phase.ofBits 0#32 = Threads.Phase.idle ∧
    enum_threads'Phase.ofBits 1#32 = Threads.Phase.busy ∧
    enum_threads'Phase.ofBits 2#32 = Threads.Phase.done := ⟨rfl, rfl, rfl⟩
attribute [local air_sem] enum_threads'Phase.ofTags
theorem enum_threads'Phase.tags :
    enum_threads'Phase.bits Threads.Phase.idle = 0#32 ∧
    enum_threads'Phase.bits Threads.Phase.busy = 1#32 ∧
    enum_threads'Phase.bits Threads.Phase.done = 2#32 := ⟨rfl, rfl, rfl⟩
attribute [local air_sem] enum_threads'Phase.tags
attribute [local air_sem] enum_threads'Phase.beq enum_threads'Phase.bne enum_threads'Phase.toBits enum_threads'Phase.ofBits_bits enum_threads'Phase.named Threads.Phase.isNamed

/-- struct `atomic.Value(threads.Phase)`: the aggregate of its fields' values, and the structure of an aggregate. -/
abbrev struct_atomic'Value!40!threads'Phase!41! : Type := Threads.atomic_Value_threads_Phase
def struct_atomic'Value!40!threads'Phase!41!.enc (v : struct_atomic'Value!40!threads'Phase!41!) : Value := (.aggCons (Value.int false 32 (enum_threads'Phase.bits v.raw)) .aggNil)
def struct_atomic'Value!40!threads'Phase!41!.dec (v : Value) : struct_atomic'Value!40!threads'Phase!41! := { raw := (enum_threads'Phase.ofBits (v.first.toBV 32)) }
attribute [local air_sem] struct_atomic'Value!40!threads'Phase!41!.enc struct_atomic'Value!40!threads'Phase!41!.dec

theorem air_atomic_Value_threads_Phase_init_name : air_atomic_Value_threads_Phase_init.name = "atomic.Value(threads.Phase).init" := rfl
theorem air_atomic_Value_threads_Phase_init_dialect : air_atomic_Value_threads_Phase_init.dialect = { version := Air2Lean.ZigVersion.v0_16_0, arch := "aarch64", os := "macos", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["aes", "aggressive_fma", "alternate_sextload_cvt_f32_pattern", "altnzcv", "am", "arith_bcc_fusion", "arith_cbz_fusion", "ccdp", "ccidx", "ccpp", "complxnum", "contextidr_el2", "crc", "disable_latency_sched_heuristic", "dit", "dotprod", "el2vmsa", "el3", "flagm", "fp16fml", "fp_armv8", "fptoint", "fullfp16", "fuse_address", "fuse_aes", "fuse_arith_logic", "fuse_crypto_eor", "fuse_csel", "fuse_literals", "jsconv", "lor", "lse", "lse2", "mpam", "neon", "nv", "pan", "pan_rwv", "pauth", "perfmon", "predres", "ras", "rcpc", "rcpc_immo", "rdm", "sb", "sel2", "sha2", "sha3", "specrestrict", "ssbs", "store_pair_suppress", "tlb_rmi", "tracev8_4", "uaops", "v8_1a", "v8_2a", "v8_3a", "v8_4a", "v8a", "vh", "zcm_fpr64", "zcm_gpr64", "zcz", "zcz_gp"], linkLibc := (some true), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_atomic_Value_threads_Phase_init_body : air_atomic_Value_threads_Phase_init.body =
  #[⟨0, 0, (.arg 0)⟩,
    ⟨5, 2, (.line 2)⟩,
    ⟨1, 3, .alloc⟩,
    ⟨2, 4, (.fieldPtr (.inst 1) 0)⟩,
    ⟨3, 2, (.store (.inst 2) (.inst 0))⟩,
    ⟨6, 2, (.line 2)⟩,
    ⟨4, 5, (.retLoad (.inst 1))⟩] := rfl
theorem air_atomic_Value_threads_Phase_init_types : air_atomic_Value_threads_Phase_init.types = #[(.enum "threads.Phase" 6 true #[("idle", (0 : Int)), ("busy", (1 : Int)), ("done", (2 : Int))]), (.struct "atomic.Value(threads.Phase)" "extern" #[("raw", 0)]), .void, (.ptr "one" false 1), (.ptr "one" false 0), .noreturn, (.int false 32)] := rfl
theorem air_atomic_Value_threads_Phase_init_layouts : air_atomic_Value_threads_Phase_init.layouts = #[{ size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_atomic_Value_threads_Phase_init_params : air_atomic_Value_threads_Phase_init.params = #[0] := rfl
theorem air_atomic_Value_threads_Phase_init_abiCalls : air_atomic_Value_threads_Phase_init.abiCalls = #[] := (rfl)
theorem air_atomic_Value_threads_Phase_init_ioModel : air_atomic_Value_threads_Phase_init.ioModel = .std := rfl
attribute [local air_sem] air_atomic_Value_threads_Phase_init_name air_atomic_Value_threads_Phase_init_dialect air_atomic_Value_threads_Phase_init_body air_atomic_Value_threads_Phase_init_types air_atomic_Value_threads_Phase_init_layouts air_atomic_Value_threads_Phase_init_params air_atomic_Value_threads_Phase_init_abiCalls air_atomic_Value_threads_Phase_init_ioModel


theorem air_atomic_Value_threads_Phase_init_slots : slotsOf air_atomic_Value_threads_Phase_init = [] := slotsOf_flat 1 (by decide +kernel)
theorem air_atomic_Value_threads_Phase_init_reg1 : regAlloc air_atomic_Value_threads_Phase_init 1 3 = true := regAlloc_flat 1 (by decide +kernel)
attribute [local air_sem ↓] air_atomic_Value_threads_Phase_init_slots air_atomic_Value_threads_Phase_init_reg1
attribute [local air_sem] air_atomic_Value_threads_Phase_init_reg1

/-- struct `atomic.Value(u32)`: the aggregate of its fields' values, and the structure of an aggregate. -/
abbrev struct_atomic'Value!40!u32!41! : Type := Threads.atomic_Value_u32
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

theorem air_bump_name : air_bump.name = "threads.bump" := rfl
theorem air_bump_dialect : air_bump.dialect = { version := Air2Lean.ZigVersion.v0_16_0, arch := "aarch64", os := "macos", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["aes", "aggressive_fma", "alternate_sextload_cvt_f32_pattern", "altnzcv", "am", "arith_bcc_fusion", "arith_cbz_fusion", "ccdp", "ccidx", "ccpp", "complxnum", "contextidr_el2", "crc", "disable_latency_sched_heuristic", "dit", "dotprod", "el2vmsa", "el3", "flagm", "fp16fml", "fp_armv8", "fptoint", "fullfp16", "fuse_address", "fuse_aes", "fuse_arith_logic", "fuse_crypto_eor", "fuse_csel", "fuse_literals", "jsconv", "lor", "lse", "lse2", "mpam", "neon", "nv", "pan", "pan_rwv", "pauth", "perfmon", "predres", "ras", "rcpc", "rcpc_immo", "rdm", "sb", "sel2", "sha2", "sha3", "specrestrict", "ssbs", "store_pair_suppress", "tlb_rmi", "tracev8_4", "uaops", "v8_1a", "v8_2a", "v8_3a", "v8_4a", "v8a", "vh", "zcm_fpr64", "zcm_gpr64", "zcz", "zcz_gp"], linkLibc := (some true), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_bump_body : air_bump.body =
  #[⟨0, 0, (.arg 0)⟩,
    ⟨24, 1, (.line 2)⟩,
    ⟨1, 4, .alloc⟩,
    ⟨2, 1, (.store (.inst 1) (.int 5 (0 : Int)))⟩,
    ⟨25, 1, (.dbg (some "i") (some (.inst 1)))⟩,
    ⟨3, 1, (.block #[⟨4, 6, (.loop #[⟨5, 1, (.block #[⟨26, 1, (.line 3)⟩,
    ⟨6, 5, (.load (.inst 1))⟩,
    ⟨27, 1, (.line 3)⟩,
    ⟨7, 4, (.fieldPtr (.inst 0) 1)⟩,
    ⟨8, 5, (.load (.inst 7))⟩,
    ⟨9, 7, (.cmp .lt (.inst 6) (.inst 8))⟩,
    ⟨10, 6, (.condBr (.inst 9) #[⟨28, 1, (.line 4)⟩,
    ⟨11, 8, (.fieldPtr (.inst 0) 0)⟩,
    ⟨29, 1, (.line 4)⟩,
    ⟨12, 9, (.load (.inst 11))⟩,
    ⟨30, 1, (.line 4)⟩,
    ⟨13, 5, (.block #[⟨31, 1, (.dbg (some "self") (some (.inst 12)))⟩,
    ⟨32, 1, (.dbg (some "operand") (some (.int 5 (1 : Int))))⟩,
    ⟨33, 1, (.dbg (some "order") (some (.enumTag 10 (5 : Int))))⟩,
    ⟨34, 1, (.line 2)⟩,
    ⟨14, 4, (.fieldPtr (.inst 12) 0)⟩,
    ⟨15, 5, (.atomicRmw .add .seqCst (.inst 14) (.int 5 (1 : Int)))⟩,
    ⟨35, 1, (.line 2)⟩,
    ⟨16, 6, (.br 13 (.inst 15))⟩])⟩,
    ⟨36, 1, (.line 5)⟩,
    ⟨37, 1, (.dbg none none)⟩,
    ⟨38, 1, (.line 3)⟩,
    ⟨17, 5, (.load (.inst 1))⟩,
    ⟨39, 1, (.line 3)⟩,
    ⟨18, 5, (.arith .add .checked (.inst 17) (.int 5 (1 : Int)))⟩,
    ⟨19, 1, (.store (.inst 1) (.inst 18))⟩,
    ⟨20, 6, (.br 5 .void)⟩] #[⟨21, 6, (.br 3 .void)⟩])⟩])⟩,
    ⟨22, 6, (.repeat 4)⟩])⟩])⟩,
    ⟨23, 6, (.ret .void)⟩] := rfl
theorem air_bump_types : air_bump.types = #[(.ptr "one" false 12), .void, (.ptr "one" false 0), (.ptr "one" true 0), (.ptr "one" false 5), (.int false 32), .noreturn, .bool, (.ptr "one" false 9), (.ptr "one" false 13), (.enum "builtin.AtomicOrder" 14 true #[("unordered", (0 : Int)), ("monotonic", (1 : Int)), ("acquire", (2 : Int)), ("release", (3 : Int)), ("acq_rel", (4 : Int)), ("seq_cst", (5 : Int))]), (.ptr "one" true 9), (.struct "threads.CounterCtx" "auto" #[("counter", 9), ("n", 5)]), (.struct "atomic.Value(u32)" "extern" #[("raw", 5)]), (.int false 3)] := rfl
theorem air_bump_layouts : air_bump.layouts = #[{ size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 16), align := (some 8), offsets := #[0, 8], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_bump_params : air_bump.params = #[0] := rfl
theorem air_bump_abiCalls : air_bump.abiCalls = #[] := (rfl)
theorem air_bump_ioModel : air_bump.ioModel = .std := rfl
attribute [local air_sem] air_bump_name air_bump_dialect air_bump_body air_bump_types air_bump_layouts air_bump_params air_bump_abiCalls air_bump_ioModel


theorem air_bump_slots : slotsOf air_bump = [] := slotsOf_flat 6 (by decide +kernel)
theorem air_bump_reg1 : regAlloc air_bump 1 4 = true := regAlloc_flat 6 (by decide +kernel)
attribute [local air_sem ↓] air_bump_slots air_bump_reg1
attribute [local air_sem] air_bump_reg1

theorem air_claim_packed7 : Cert.PackedLaw (enumPacked false 32 true #[("idle", 0), ("busy", 1), ("done", 2)]) (inferInstance : Zig.Packed (enum_threads'Phase) ((enumPacked false 32 true #[("idle", 0), ("busy", 1), ("done", 2)])).bits) (fun e => Value.int false 32 (enum_threads'Phase.bits e)) (fun x => (enum_threads'Phase.ofBits (x.toBV 32))) :=
  Cert.PackedLaw.enum (name := "threads.Phase") (tag := 0) (dec := enum_threads'Phase.ofBits) (Cert.PackedVia.enum (name := "threads.Phase") (tag := 0) (bits := enum_threads'Phase.bits) (dec := enum_threads'Phase.ofBits) (ofInt := Threads.Phase.ofInt?) (dflt := default)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun e => enum_threads'Phase.named e) (fun b => named_tree Threads.Phase.tags (by decide +kernel) (by decide +kernel) b) (fun _ => rfl) (fun _ h => enum_threads'Phase.inv h)) (fun _ h => enum_threads'Phase.inv h)
theorem air_claim_slots : slotsOf air_claim = [] := slotsOf_flat 4 (by decide +kernel)
attribute [local air_sem ↓] air_claim_slots

/-- struct `mem.Allocator`: the aggregate of its fields' values, and the structure of an aggregate. -/
abbrev struct_mem'Allocator : Type := Threads.mem_Allocator
def struct_mem'Allocator.enc (v : struct_mem'Allocator) : Value := (.aggCons (Value.ptr v.ptr) (.aggCons (Value.ptr v.vtable) .aggNil))
def struct_mem'Allocator.dec (v : Value) : struct_mem'Allocator := { ptr := (Value.toPtr v.first), vtable := (Value.toPtr v.rest.first) }
attribute [local air_sem] struct_mem'Allocator.enc struct_mem'Allocator.dec

/-- struct `Thread.SpawnConfig`: the aggregate of its fields' values, and the structure of an aggregate. -/
abbrev struct_Thread'SpawnConfig : Type := Threads.Thread_SpawnConfig
def struct_Thread'SpawnConfig.enc (v : struct_Thread'SpawnConfig) : Value := (.aggCons (Value.int false 64 v.stack_size) (.aggCons (Value.ofOpt (fun x => (struct_mem'Allocator.enc x)) v.allocator) .aggNil))
def struct_Thread'SpawnConfig.dec (v : Value) : struct_Thread'SpawnConfig := { stack_size := (Value.toBV 64 v.first), allocator := (Value.toOpt (fun x => (struct_mem'Allocator.dec x)) v.rest.first) }
attribute [local air_sem] struct_Thread'SpawnConfig.enc struct_Thread'SpawnConfig.dec

theorem air_claimOnce_packed5 : Cert.PackedLaw (enumPacked false 32 true #[("idle", 0), ("busy", 1), ("done", 2)]) (inferInstance : Zig.Packed (enum_threads'Phase) ((enumPacked false 32 true #[("idle", 0), ("busy", 1), ("done", 2)])).bits) (fun e => Value.int false 32 (enum_threads'Phase.bits e)) (fun x => (enum_threads'Phase.ofBits (x.toBV 32))) :=
  Cert.PackedLaw.enum (name := "threads.Phase") (tag := 0) (dec := enum_threads'Phase.ofBits) (Cert.PackedVia.enum (name := "threads.Phase") (tag := 0) (bits := enum_threads'Phase.bits) (dec := enum_threads'Phase.ofBits) (ofInt := Threads.Phase.ofInt?) (dflt := default)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun e => enum_threads'Phase.named e) (fun b => named_tree Threads.Phase.tags (by decide +kernel) (by decide +kernel) b) (fun _ => rfl) (fun _ h => enum_threads'Phase.inv h)) (fun _ h => enum_threads'Phase.inv h)
theorem air_claimOnce_name : air_claimOnce.name = "threads.claimOnce" := rfl
theorem air_claimOnce_dialect : air_claimOnce.dialect = { version := Air2Lean.ZigVersion.v0_16_0, arch := "aarch64", os := "macos", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["aes", "aggressive_fma", "alternate_sextload_cvt_f32_pattern", "altnzcv", "am", "arith_bcc_fusion", "arith_cbz_fusion", "ccdp", "ccidx", "ccpp", "complxnum", "contextidr_el2", "crc", "disable_latency_sched_heuristic", "dit", "dotprod", "el2vmsa", "el3", "flagm", "fp16fml", "fp_armv8", "fptoint", "fullfp16", "fuse_address", "fuse_aes", "fuse_arith_logic", "fuse_crypto_eor", "fuse_csel", "fuse_literals", "jsconv", "lor", "lse", "lse2", "mpam", "neon", "nv", "pan", "pan_rwv", "pauth", "perfmon", "predres", "ras", "rcpc", "rcpc_immo", "rdm", "sb", "sel2", "sha2", "sha3", "specrestrict", "ssbs", "store_pair_suppress", "tlb_rmi", "tracev8_4", "uaops", "v8_1a", "v8_2a", "v8_3a", "v8_4a", "v8a", "vh", "zcm_fpr64", "zcm_gpr64", "zcz", "zcz_gp"], linkLibc := (some true), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_claimOnce_body : air_claimOnce.body =
  #[⟨42, 1, (.line 2)⟩,
    ⟨0, 2, .alloc⟩,
    ⟨43, 1, (.line 2)⟩,
    ⟨1, 3, (.call (.func "atomic.Value(threads.Phase).init" false none) #[(.enumTag 5 (0 : Int))])⟩,
    ⟨2, 1, (.store (.inst 0) (.inst 1))⟩,
    ⟨44, 1, (.dbg (some "phase") (some (.inst 0)))⟩,
    ⟨45, 1, (.line 3)⟩,
    ⟨3, 6, .alloc⟩,
    ⟨46, 1, (.line 3)⟩,
    ⟨4, 7, (.call (.func "atomic.Value(u32).init" false none) #[(.int 9 (0 : Int))])⟩,
    ⟨5, 1, (.store (.inst 3) (.inst 4))⟩,
    ⟨47, 1, (.dbg (some "wins") (some (.inst 3)))⟩,
    ⟨48, 1, (.line 4)⟩,
    ⟨6, 10, .alloc⟩,
    ⟨7, 11, (.fieldPtr (.inst 6) 0)⟩,
    ⟨8, 1, (.store (.inst 7) (.inst 0))⟩,
    ⟨9, 12, (.fieldPtr (.inst 6) 1)⟩,
    ⟨10, 1, (.store (.inst 9) (.inst 3))⟩,
    ⟨49, 1, (.dbg (some "ctx") (some (.inst 6)))⟩,
    ⟨50, 1, (.line 5)⟩,
    ⟨11, 13, (.aggregateInit #[(.inst 6)])⟩,
    ⟨51, 1, (.line 5)⟩,
    ⟨12, 14, (.call (.func "Thread.spawn__anon_2fe511292441" false (some "threads.claim")) #[(.agg 16 #[(.int 17 (16777216 : Int)), (.optNull 18)]), (.inst 11)])⟩,
    ⟨13, 19, (.try (.inst 12) #[⟨14, 20, (.errCode (.inst 12))⟩,
    ⟨52, 1, (.line 5)⟩,
    ⟨15, 21, (.bitcast false (.inst 14))⟩,
    ⟨16, 0, (.wrapErr (.inst 15))⟩,
    ⟨17, 22, (.ret (.inst 16))⟩])⟩,
    ⟨53, 1, (.dbg (some "h1") (some (.inst 13)))⟩,
    ⟨54, 1, (.line 7)⟩,
    ⟨18, 13, (.aggregateInit #[(.inst 6)])⟩,
    ⟨55, 1, (.line 7)⟩,
    ⟨19, 14, (.call (.func "Thread.spawn__anon_2fe511292441" false (some "threads.claim")) #[(.agg 16 #[(.int 17 (16777216 : Int)), (.optNull 18)]), (.inst 18)])⟩,
    ⟨20, 19, (.try (.inst 19) #[⟨21, 20, (.errCode (.inst 19))⟩,
    ⟨56, 1, (.line 6)⟩,
    ⟨57, 1, (.line 6)⟩,
    ⟨22, 1, (.call (.func "Thread.join" false none) #[(.inst 13)])⟩,
    ⟨58, 1, (.line 7)⟩,
    ⟨23, 21, (.bitcast false (.inst 21))⟩,
    ⟨24, 0, (.wrapErr (.inst 23))⟩,
    ⟨25, 22, (.ret (.inst 24))⟩])⟩,
    ⟨59, 1, (.dbg (some "h2") (some (.inst 20)))⟩,
    ⟨60, 1, (.line 8)⟩,
    ⟨61, 1, (.line 8)⟩,
    ⟨26, 1, (.call (.func "Thread.join" false none) #[(.inst 13)])⟩,
    ⟨62, 1, (.line 9)⟩,
    ⟨63, 1, (.line 9)⟩,
    ⟨27, 1, (.call (.func "Thread.join" false none) #[(.inst 20)])⟩,
    ⟨64, 1, (.line 10)⟩,
    ⟨28, 26, (.bitcast false (.inst 3))⟩,
    ⟨65, 1, (.line 10)⟩,
    ⟨29, 9, (.block #[⟨66, 1, (.dbg (some "self") (some (.inst 28)))⟩,
    ⟨67, 1, (.dbg (some "order") (some (.enumTag 27 (5 : Int))))⟩,
    ⟨68, 1, (.line 2)⟩,
    ⟨30, 30, (.fieldPtr (.inst 28) 0)⟩,
    ⟨31, 9, (.atomicLoad (.inst 30) .seqCst)⟩,
    ⟨69, 1, (.line 2)⟩,
    ⟨32, 22, (.br 29 (.inst 31))⟩])⟩,
    ⟨70, 1, (.line 10)⟩,
    ⟨33, 31, (.bitcast false (.inst 0))⟩,
    ⟨71, 1, (.line 10)⟩,
    ⟨34, 5, (.block #[⟨72, 1, (.dbg (some "self") (some (.inst 33)))⟩,
    ⟨73, 1, (.dbg (some "order") (some (.enumTag 27 (5 : Int))))⟩,
    ⟨74, 1, (.line 2)⟩,
    ⟨35, 34, (.fieldPtr (.inst 33) 0)⟩,
    ⟨36, 5, (.atomicLoad (.inst 35) .seqCst)⟩,
    ⟨75, 1, (.line 2)⟩,
    ⟨37, 22, (.br 34 (.inst 36))⟩])⟩,
    ⟨38, 9, (.bitcast false (.inst 34))⟩,
    ⟨76, 1, (.line 10)⟩,
    ⟨39, 9, (.arith .add .checked (.inst 29) (.inst 38))⟩,
    ⟨77, 1, (.line 10)⟩,
    ⟨40, 0, (.wrapErrPayload (.inst 39))⟩,
    ⟨41, 22, (.ret (.inst 40))⟩] := rfl
theorem air_claimOnce_types : air_claimOnce.types = #[(.errorUnion 21 9), .void, (.ptr "one" false 3), (.struct "atomic.Value(threads.Phase)" "extern" #[("raw", 5)]), (.other "fn (threads.Phase) atomic.Value(threads.Phase)"), (.enum "threads.Phase" 9 true #[("idle", (0 : Int)), ("busy", (1 : Int)), ("done", (2 : Int))]), (.ptr "one" false 7), (.struct "atomic.Value(u32)" "extern" #[("raw", 9)]), (.other "fn (u32) atomic.Value(u32)"), (.int false 32), (.ptr "one" false 35), (.ptr "one" false 2), (.ptr "one" false 6), (.tuple #[10]), (.errorUnion 20 19), (.other "fn (Thread.SpawnConfig, struct { *threads.ClaimCtx }) error{LockedMemoryLimitExceeded,OutOfMemory,SystemResources,ThreadQuotaExceeded,Unexpected}!Thread"), (.struct "Thread.SpawnConfig" "auto" #[("stack_size", 17), ("allocator", 18)]), (.int false 64), (.optional 36), .thread, (.errorSet (some #["LockedMemoryLimitExceeded", "OutOfMemory", "SystemResources", "ThreadQuotaExceeded", "Unexpected"])), (.errorSet (some #["LockedMemoryLimitExceeded", "OutOfMemory", "SystemResources", "ThreadQuotaExceeded", "Unexpected"])), .noreturn, (.ptr "one" false 19), (.ptr "one" true 19), (.other "fn (Thread) void"), (.ptr "one" true 7), (.enum "builtin.AtomicOrder" 38 true #[("unordered", (0 : Int)), ("monotonic", (1 : Int)), ("acquire", (2 : Int)), ("release", (3 : Int)), ("acq_rel", (4 : Int)), ("seq_cst", (5 : Int))]), (.ptr "one" false 26), (.ptr "one" true 26), (.ptr "one" true 9), (.ptr "one" true 3), (.ptr "one" false 31), (.ptr "one" true 31), (.ptr "one" true 5), (.struct "threads.ClaimCtx" "auto" #[("phase", 2), ("wins", 6)]), (.struct "mem.Allocator" "auto" #[("ptr", 39), ("vtable", 40)]), (.struct "Thread.PosixThreadImpl" "auto" #[("handle", 41)]), (.int false 3), (.ptr "one" false 42), (.ptr "one" true 43), (.ptr "one" false 44), (.opaque "anyopaque"), (.struct "mem.Allocator.VTable" "auto" #[("alloc", 45), ("resize", 46), ("remap", 47), ("free", 48)]), (.opaque "c.pthread_t__opaque_1"), (.ptr "one" true 49), (.ptr "one" true 50), (.ptr "one" true 51), (.ptr "one" true 52), (.other "fn (*anyopaque, usize, mem.Alignment, usize) ?[*]u8"), (.other "fn (*anyopaque, []u8, mem.Alignment, usize, usize) bool"), (.other "fn (*anyopaque, []u8, mem.Alignment, usize, usize) ?[*]u8"), (.other "fn (*anyopaque, []u8, mem.Alignment, usize) void")] := rfl
theorem air_claimOnce_layouts : air_claimOnce.layouts = #[{ size := (some 8), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 16), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 32), align := (some 8), offsets := #[0, 8], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 24), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 2), align := (some 2), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 2), align := (some 2), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 16), align := (some 8), offsets := #[0, 8], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 16), align := (some 8), offsets := #[0, 8], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 1), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 1), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 32), align := (some 8), offsets := #[0, 8, 16, 24], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_claimOnce_params : air_claimOnce.params = #[] := rfl
theorem air_claimOnce_abiCalls : air_claimOnce.abiCalls = #[] := (rfl)
theorem air_claimOnce_ioModel : air_claimOnce.ioModel = .std := rfl
attribute [local air_sem] air_claimOnce_name air_claimOnce_dialect air_claimOnce_body air_claimOnce_types air_claimOnce_layouts air_claimOnce_params air_claimOnce_abiCalls air_claimOnce_ioModel

theorem air_claimOnce_typed3 (n : Nat) : Typed air_claimOnce (n + 2) 3 struct_atomic'Value!40!threads'Phase!41!.enc struct_atomic'Value!40!threads'Phase!41!.dec :=
  ((Typed.struct (f := air_claimOnce) (n := n + 1) (t := 3) (toFields := (fun v : struct_atomic'Value!40!threads'Phase!41! => (v.raw))) (ofFields := (fun t : (enum_threads'Phase) => ({ raw := t } : struct_atomic'Value!40!threads'Phase!41!))) (fields := #[("raw", 5)]) rfl rfl (fun _ => rfl) (TypedFields.last (Typed.enum (f := air_claimOnce) (n := n + 0) (t := 5) (bits := enum_threads'Phase.bits) (dec := enum_threads'Phase.ofBits) rfl rfl (fun e => enum_threads'Phase.named e) (fun _ h => enum_threads'Phase.inv h)))) : _)
theorem air_claimOnce_stored3 (n : Nat) :
    Stored air_claimOnce.noBody (n + 2) 3 struct_atomic'Value!40!threads'Phase!41!.enc (inferInstance : Zig.Enc struct_atomic'Value!40!threads'Phase!41!) :=
  ((Stored.struct (f := air_claimOnce.noBody) (n := n + 1) (t := 3) (toFields := (fun v : struct_atomic'Value!40!threads'Phase!41! => (v.raw))) (ofFields := (fun t : (enum_threads'Phase) => ({ raw := t } : struct_atomic'Value!40!threads'Phase!41!))) (fields := #[("raw", 5)]) (l := { size := (some 4), align := (some 4), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }) rfl rfl rfl rfl rfl rfl (fun _ => rfl) (StoredFields.last (Stored.enum (f := air_claimOnce.noBody) (n := n + 0) (t := 5) (g := (inferInstance : Zig.Enc enum_threads'Phase)) (bits := enum_threads'Phase.bits) (dec := enum_threads'Phase.ofBits) (ofInt := Threads.Phase.ofInt?) (dflt := default) rfl rfl rfl rfl rfl (fun _ => rfl) (fun _ => bind_congr fun _ => by generalize Threads.Phase.ofInt? _ = x; cases x <;> rfl) (fun b => named_tree Threads.Phase.tags (by decide +kernel) (by decide +kernel) b) (fun _ => rfl) (fun _ h => enum_threads'Phase.inv h)))) : _)
theorem air_claimOnce_store3 (p : Zig.Ptr) (al : Nat) (w : Value) (h : Encodes struct_atomic'Value!40!threads'Phase!41!.enc struct_atomic'Value!40!threads'Phase!41!.dec w) :
    storeEnc air_claimOnce (some 3) p al w = Zig.store al p (struct_atomic'Value!40!threads'Phase!41!.dec w) :=
  Stored.storeEnc (air_claimOnce_stored3 52) (encFor_dict rfl rfl rfl) (air_claimOnce_typed3 52) p al h
theorem air_claimOnce_storeUndef3 (p : Zig.Ptr) (al : Nat) : storeUndefEnc air_claimOnce 3 p al = Zig.storeUndef struct_atomic'Value!40!threads'Phase!41! al p :=
  Stored.storeUndefEnc (air_claimOnce_stored3 52) (encFor_dict rfl rfl rfl) p al
theorem air_claimOnce_typed7 (n : Nat) : Typed air_claimOnce (n + 2) 7 struct_atomic'Value!40!u32!41!.enc struct_atomic'Value!40!u32!41!.dec :=
  ((Typed.struct (f := air_claimOnce) (n := n + 1) (t := 7) (toFields := (fun v : struct_atomic'Value!40!u32!41! => (v.raw))) (ofFields := (fun t : (BitVec 32) => ({ raw := t } : struct_atomic'Value!40!u32!41!))) (fields := #[("raw", 9)]) rfl rfl (fun _ => rfl) (TypedFields.last (Typed.int (f := air_claimOnce) (n := n + 0) (t := 9) (s := false) (w := 32) rfl))) : _)
theorem air_claimOnce_stored7 (n : Nat) :
    Stored air_claimOnce.noBody (n + 2) 7 struct_atomic'Value!40!u32!41!.enc (inferInstance : Zig.Enc struct_atomic'Value!40!u32!41!) :=
  ((Stored.struct (f := air_claimOnce.noBody) (n := n + 1) (t := 7) (toFields := (fun v : struct_atomic'Value!40!u32!41! => (v.raw))) (ofFields := (fun t : (BitVec 32) => ({ raw := t } : struct_atomic'Value!40!u32!41!))) (fields := #[("raw", 9)]) (l := { size := (some 4), align := (some 4), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }) rfl rfl rfl rfl rfl rfl (fun _ => rfl) (StoredFields.last (Stored.int (f := air_claimOnce.noBody) (n := n + 0) (t := 9) (s := false) (w := 32) rfl rfl))) : _)
theorem air_claimOnce_store7 (p : Zig.Ptr) (al : Nat) (w : Value) (h : Encodes struct_atomic'Value!40!u32!41!.enc struct_atomic'Value!40!u32!41!.dec w) :
    storeEnc air_claimOnce (some 7) p al w = Zig.store al p (struct_atomic'Value!40!u32!41!.dec w) :=
  Stored.storeEnc (air_claimOnce_stored7 52) (encFor_dict rfl rfl rfl) (air_claimOnce_typed7 52) p al h
theorem air_claimOnce_storeUndef7 (p : Zig.Ptr) (al : Nat) : storeUndefEnc air_claimOnce 7 p al = Zig.storeUndef struct_atomic'Value!40!u32!41! al p :=
  Stored.storeUndefEnc (air_claimOnce_stored7 52) (encFor_dict rfl rfl rfl) p al
attribute [local air_sem ↓] air_claimOnce_store3 air_claimOnce_storeUndef3 air_claimOnce_store7 air_claimOnce_storeUndef7

theorem air_claimOnce_slots : slotsOf air_claimOnce = [(0, 4, 4), (3, 4, 4), (6, 16, 8)] := slotsOf_flat 2 (by decide +kernel)
theorem air_claimOnce_reg0 : regAlloc air_claimOnce 0 2 = false := regAlloc_flat 2 (by decide +kernel)
theorem air_claimOnce_copy0 : copyAlloc air_claimOnce 0 2 = false := copyAlloc_flat 2 (by decide +kernel)
theorem air_claimOnce_reg3 : regAlloc air_claimOnce 3 6 = false := regAlloc_flat 2 (by decide +kernel)
theorem air_claimOnce_copy3 : copyAlloc air_claimOnce 3 6 = false := copyAlloc_flat 2 (by decide +kernel)
theorem air_claimOnce_reg6 : regAlloc air_claimOnce 6 10 = false := regAlloc_flat 2 (by decide +kernel)
theorem air_claimOnce_copy6 : copyAlloc air_claimOnce 6 10 = false := copyAlloc_flat 2 (by decide +kernel)
attribute [local air_sem ↓] air_claimOnce_slots air_claimOnce_reg0 air_claimOnce_copy0 air_claimOnce_reg3 air_claimOnce_copy3 air_claimOnce_reg6 air_claimOnce_copy6
attribute [local air_sem] air_claimOnce_reg0 air_claimOnce_copy0 air_claimOnce_reg3 air_claimOnce_copy3 air_claimOnce_reg6 air_claimOnce_copy6

theorem air_disjoint_name : air_disjoint.name = "threads.disjoint" := rfl
theorem air_disjoint_dialect : air_disjoint.dialect = { version := Air2Lean.ZigVersion.v0_16_0, arch := "aarch64", os := "macos", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["aes", "aggressive_fma", "alternate_sextload_cvt_f32_pattern", "altnzcv", "am", "arith_bcc_fusion", "arith_cbz_fusion", "ccdp", "ccidx", "ccpp", "complxnum", "contextidr_el2", "crc", "disable_latency_sched_heuristic", "dit", "dotprod", "el2vmsa", "el3", "flagm", "fp16fml", "fp_armv8", "fptoint", "fullfp16", "fuse_address", "fuse_aes", "fuse_arith_logic", "fuse_crypto_eor", "fuse_csel", "fuse_literals", "jsconv", "lor", "lse", "lse2", "mpam", "neon", "nv", "pan", "pan_rwv", "pauth", "perfmon", "predres", "ras", "rcpc", "rcpc_immo", "rdm", "sb", "sel2", "sha2", "sha3", "specrestrict", "ssbs", "store_pair_suppress", "tlb_rmi", "tracev8_4", "uaops", "v8_1a", "v8_2a", "v8_3a", "v8_4a", "v8a", "vh", "zcm_fpr64", "zcm_gpr64", "zcz", "zcz_gp"], linkLibc := (some true), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_disjoint_body : air_disjoint.body =
  #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 0, (.arg 1)⟩,
    ⟨38, 2, (.line 2)⟩,
    ⟨2, 3, .alloc⟩,
    ⟨3, 2, (.store (.inst 2) (.int 0 (0 : Int)))⟩,
    ⟨39, 2, (.dbg (some "x") (some (.inst 2)))⟩,
    ⟨40, 2, (.line 3)⟩,
    ⟨4, 3, .alloc⟩,
    ⟨5, 2, (.store (.inst 4) (.int 0 (0 : Int)))⟩,
    ⟨41, 2, (.dbg (some "y") (some (.inst 4)))⟩,
    ⟨42, 2, (.line 4)⟩,
    ⟨6, 4, .alloc⟩,
    ⟨7, 5, (.fieldPtr (.inst 6) 0)⟩,
    ⟨8, 2, (.store (.inst 7) (.inst 2))⟩,
    ⟨9, 3, (.fieldPtr (.inst 6) 1)⟩,
    ⟨10, 2, (.store (.inst 9) (.inst 0))⟩,
    ⟨43, 2, (.dbg (some "c1") (some (.inst 6)))⟩,
    ⟨44, 2, (.line 5)⟩,
    ⟨11, 4, .alloc⟩,
    ⟨12, 5, (.fieldPtr (.inst 11) 0)⟩,
    ⟨13, 2, (.store (.inst 12) (.inst 4))⟩,
    ⟨14, 3, (.fieldPtr (.inst 11) 1)⟩,
    ⟨15, 2, (.store (.inst 14) (.inst 1))⟩,
    ⟨45, 2, (.dbg (some "c2") (some (.inst 11)))⟩,
    ⟨46, 2, (.line 6)⟩,
    ⟨16, 6, (.aggregateInit #[(.inst 6)])⟩,
    ⟨47, 2, (.line 6)⟩,
    ⟨17, 7, (.call (.func "Thread.spawn__anon_38b097f79758" false (some "threads.writeFlag")) #[(.agg 9 #[(.int 10 (16777216 : Int)), (.optNull 11)]), (.inst 16)])⟩,
    ⟨18, 12, (.try (.inst 17) #[⟨19, 13, (.errCode (.inst 17))⟩,
    ⟨48, 2, (.line 6)⟩,
    ⟨20, 14, (.bitcast false (.inst 19))⟩,
    ⟨21, 1, (.wrapErr (.inst 20))⟩,
    ⟨22, 15, (.ret (.inst 21))⟩])⟩,
    ⟨49, 2, (.dbg (some "h1") (some (.inst 18)))⟩,
    ⟨50, 2, (.line 8)⟩,
    ⟨23, 6, (.aggregateInit #[(.inst 11)])⟩,
    ⟨51, 2, (.line 8)⟩,
    ⟨24, 7, (.call (.func "Thread.spawn__anon_38b097f79758" false (some "threads.writeFlag")) #[(.agg 9 #[(.int 10 (16777216 : Int)), (.optNull 11)]), (.inst 23)])⟩,
    ⟨25, 12, (.try (.inst 24) #[⟨26, 13, (.errCode (.inst 24))⟩,
    ⟨52, 2, (.line 7)⟩,
    ⟨53, 2, (.line 7)⟩,
    ⟨27, 2, (.call (.func "Thread.join" false none) #[(.inst 18)])⟩,
    ⟨54, 2, (.line 8)⟩,
    ⟨28, 14, (.bitcast false (.inst 26))⟩,
    ⟨29, 1, (.wrapErr (.inst 28))⟩,
    ⟨30, 15, (.ret (.inst 29))⟩])⟩,
    ⟨55, 2, (.dbg (some "h2") (some (.inst 25)))⟩,
    ⟨56, 2, (.line 9)⟩,
    ⟨57, 2, (.line 9)⟩,
    ⟨31, 2, (.call (.func "Thread.join" false none) #[(.inst 18)])⟩,
    ⟨58, 2, (.line 10)⟩,
    ⟨59, 2, (.line 10)⟩,
    ⟨32, 2, (.call (.func "Thread.join" false none) #[(.inst 25)])⟩,
    ⟨60, 2, (.line 11)⟩,
    ⟨33, 0, (.load (.inst 2))⟩,
    ⟨34, 0, (.load (.inst 4))⟩,
    ⟨35, 0, (.arith .add .wrap (.inst 33) (.inst 34))⟩,
    ⟨61, 2, (.line 11)⟩,
    ⟨36, 1, (.wrapErrPayload (.inst 35))⟩,
    ⟨37, 15, (.ret (.inst 36))⟩] := rfl
theorem air_disjoint_types : air_disjoint.types = #[(.int false 32), (.errorUnion 14 0), .void, (.ptr "one" false 0), (.ptr "one" false 19), (.ptr "one" false 3), (.tuple #[4]), (.errorUnion 13 12), (.other "fn (Thread.SpawnConfig, struct { *threads.RaceCtx }) error{LockedMemoryLimitExceeded,OutOfMemory,SystemResources,ThreadQuotaExceeded,Unexpected}!Thread"), (.struct "Thread.SpawnConfig" "auto" #[("stack_size", 10), ("allocator", 11)]), (.int false 64), (.optional 20), .thread, (.errorSet (some #["LockedMemoryLimitExceeded", "OutOfMemory", "SystemResources", "ThreadQuotaExceeded", "Unexpected"])), (.errorSet (some #["LockedMemoryLimitExceeded", "OutOfMemory", "SystemResources", "ThreadQuotaExceeded", "Unexpected"])), .noreturn, (.ptr "one" false 12), (.ptr "one" true 12), (.other "fn (Thread) void"), (.struct "threads.RaceCtx" "auto" #[("flag", 3), ("val", 0)]), (.struct "mem.Allocator" "auto" #[("ptr", 22), ("vtable", 23)]), (.struct "Thread.PosixThreadImpl" "auto" #[("handle", 24)]), (.ptr "one" false 25), (.ptr "one" true 26), (.ptr "one" false 27), (.opaque "anyopaque"), (.struct "mem.Allocator.VTable" "auto" #[("alloc", 28), ("resize", 29), ("remap", 30), ("free", 31)]), (.opaque "c.pthread_t__opaque_1"), (.ptr "one" true 32), (.ptr "one" true 33), (.ptr "one" true 34), (.ptr "one" true 35), (.other "fn (*anyopaque, usize, mem.Alignment, usize) ?[*]u8"), (.other "fn (*anyopaque, []u8, mem.Alignment, usize, usize) bool"), (.other "fn (*anyopaque, []u8, mem.Alignment, usize, usize) ?[*]u8"), (.other "fn (*anyopaque, []u8, mem.Alignment, usize) void")] := rfl
theorem air_disjoint_layouts : air_disjoint.layouts = #[{ size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 16), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 32), align := (some 8), offsets := #[0, 8], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 24), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 2), align := (some 2), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 2), align := (some 2), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 16), align := (some 8), offsets := #[0, 8], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 16), align := (some 8), offsets := #[0, 8], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 1), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 1), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 32), align := (some 8), offsets := #[0, 8, 16, 24], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_disjoint_params : air_disjoint.params = #[0, 0] := rfl
theorem air_disjoint_abiCalls : air_disjoint.abiCalls = #[] := (rfl)
theorem air_disjoint_ioModel : air_disjoint.ioModel = .std := rfl
attribute [local air_sem] air_disjoint_name air_disjoint_dialect air_disjoint_body air_disjoint_types air_disjoint_layouts air_disjoint_params air_disjoint_abiCalls air_disjoint_ioModel


theorem air_disjoint_slots : slotsOf air_disjoint = [(2, 4, 4), (4, 4, 4), (6, 16, 8), (11, 16, 8)] := slotsOf_flat 2 (by decide +kernel)
theorem air_disjoint_reg2 : regAlloc air_disjoint 2 3 = false := regAlloc_flat 2 (by decide +kernel)
theorem air_disjoint_copy2 : copyAlloc air_disjoint 2 3 = false := copyAlloc_flat 2 (by decide +kernel)
theorem air_disjoint_reg4 : regAlloc air_disjoint 4 3 = false := regAlloc_flat 2 (by decide +kernel)
theorem air_disjoint_copy4 : copyAlloc air_disjoint 4 3 = false := copyAlloc_flat 2 (by decide +kernel)
theorem air_disjoint_reg6 : regAlloc air_disjoint 6 4 = false := regAlloc_flat 2 (by decide +kernel)
theorem air_disjoint_copy6 : copyAlloc air_disjoint 6 4 = false := copyAlloc_flat 2 (by decide +kernel)
theorem air_disjoint_reg11 : regAlloc air_disjoint 11 4 = false := regAlloc_flat 2 (by decide +kernel)
theorem air_disjoint_copy11 : copyAlloc air_disjoint 11 4 = false := copyAlloc_flat 2 (by decide +kernel)
attribute [local air_sem ↓] air_disjoint_slots air_disjoint_reg2 air_disjoint_copy2 air_disjoint_reg4 air_disjoint_copy4 air_disjoint_reg6 air_disjoint_copy6 air_disjoint_reg11 air_disjoint_copy11
attribute [local air_sem] air_disjoint_reg2 air_disjoint_copy2 air_disjoint_reg4 air_disjoint_copy4 air_disjoint_reg6 air_disjoint_copy6 air_disjoint_reg11 air_disjoint_copy11

/-- struct `threads.CounterCtx`: the aggregate of its fields' values, and the structure of an aggregate. -/
abbrev struct_threads'CounterCtx : Type := Threads.CounterCtx
def struct_threads'CounterCtx.enc (v : struct_threads'CounterCtx) : Value := (.aggCons (Value.ptr v.counter) (.aggCons (Value.int false 32 v.n) .aggNil))
def struct_threads'CounterCtx.dec (v : Value) : struct_threads'CounterCtx := { counter := (Value.toPtr v.first), n := (Value.toBV 32 v.rest.first) }
attribute [local air_sem] struct_threads'CounterCtx.enc struct_threads'CounterCtx.dec

theorem air_parallelCounter_name : air_parallelCounter.name = "threads.parallelCounter" := rfl
theorem air_parallelCounter_dialect : air_parallelCounter.dialect = { version := Air2Lean.ZigVersion.v0_16_0, arch := "aarch64", os := "macos", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["aes", "aggressive_fma", "alternate_sextload_cvt_f32_pattern", "altnzcv", "am", "arith_bcc_fusion", "arith_cbz_fusion", "ccdp", "ccidx", "ccpp", "complxnum", "contextidr_el2", "crc", "disable_latency_sched_heuristic", "dit", "dotprod", "el2vmsa", "el3", "flagm", "fp16fml", "fp_armv8", "fptoint", "fullfp16", "fuse_address", "fuse_aes", "fuse_arith_logic", "fuse_crypto_eor", "fuse_csel", "fuse_literals", "jsconv", "lor", "lse", "lse2", "mpam", "neon", "nv", "pan", "pan_rwv", "pauth", "perfmon", "predres", "ras", "rcpc", "rcpc_immo", "rdm", "sb", "sel2", "sha2", "sha3", "specrestrict", "ssbs", "store_pair_suppress", "tlb_rmi", "tracev8_4", "uaops", "v8_1a", "v8_2a", "v8_3a", "v8_4a", "v8a", "vh", "zcm_fpr64", "zcm_gpr64", "zcz", "zcz_gp"], linkLibc := (some true), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_parallelCounter_body : air_parallelCounter.body =
  #[⟨0, 0, (.arg 0)⟩,
    ⟨108, 2, (.line 2)⟩,
    ⟨1, 3, .alloc⟩,
    ⟨109, 2, (.line 2)⟩,
    ⟨2, 4, (.call (.func "atomic.Value(u32).init" false none) #[(.int 0 (0 : Int))])⟩,
    ⟨3, 2, (.store (.inst 1) (.inst 2))⟩,
    ⟨110, 2, (.dbg (some "counter") (some (.inst 1)))⟩,
    ⟨111, 2, (.line 3)⟩,
    ⟨4, 6, .alloc⟩,
    ⟨5, 2, (.store (.inst 4) (.undef 7))⟩,
    ⟨112, 2, (.dbg (some "ctxs") (some (.inst 4)))⟩,
    ⟨6, 8, .alloc⟩,
    ⟨7, 2, (.store (.inst 6) (.int 9 (0 : Int)))⟩,
    ⟨113, 2, (.line 4)⟩,
    ⟨8, 2, (.block #[⟨9, 10, (.loop #[⟨10, 9, (.load (.inst 6))⟩,
    ⟨11, 2, (.block #[⟨12, 11, (.bitcast false (.inst 10))⟩,
    ⟨13, 12, (.cmp .lt (.inst 12) (.int 11 (4 : Int)))⟩,
    ⟨14, 10, (.condBr (.inst 13) #[⟨15, 13, (.elemPtr (.inst 4) (.inst 10))⟩,
    ⟨114, 2, (.dbg (some "c") (some (.inst 15)))⟩,
    ⟨115, 2, (.line 4)⟩,
    ⟨16, 14, (.fieldPtr (.inst 15) 0)⟩,
    ⟨17, 2, (.store (.inst 16) (.inst 1))⟩,
    ⟨18, 15, (.fieldPtr (.inst 15) 1)⟩,
    ⟨19, 2, (.store (.inst 18) (.inst 0))⟩,
    ⟨116, 2, (.line 4)⟩,
    ⟨117, 2, (.dbg none none)⟩,
    ⟨20, 10, (.br 11 .void)⟩] #[⟨21, 10, (.br 8 .void)⟩])⟩])⟩,
    ⟨22, 9, (.arith .add .unchecked (.inst 10) (.int 9 (1 : Int)))⟩,
    ⟨23, 2, (.store (.inst 6) (.inst 22))⟩,
    ⟨24, 10, (.repeat 9)⟩])⟩])⟩,
    ⟨118, 2, (.line 5)⟩,
    ⟨25, 16, .alloc⟩,
    ⟨26, 2, (.store (.inst 25) (.undef 17))⟩,
    ⟨119, 2, (.dbg (some "handles") (some (.inst 25)))⟩,
    ⟨120, 2, (.line 6)⟩,
    ⟨27, 8, .alloc⟩,
    ⟨28, 2, (.store (.inst 27) (.int 9 (0 : Int)))⟩,
    ⟨121, 2, (.dbg (some "started") (some (.inst 27)))⟩,
    ⟨29, 8, .alloc⟩,
    ⟨30, 2, (.store (.inst 29) (.int 9 (0 : Int)))⟩,
    ⟨122, 2, (.line 8)⟩,
    ⟨31, 2, (.block #[⟨32, 10, (.loop #[⟨33, 9, (.load (.inst 29))⟩,
    ⟨34, 2, (.block #[⟨35, 11, (.bitcast false (.inst 33))⟩,
    ⟨36, 12, (.cmp .lt (.inst 35) (.int 11 (4 : Int)))⟩,
    ⟨37, 10, (.condBr (.inst 36) #[⟨38, 18, (.elemPtr (.inst 25) (.inst 33))⟩,
    ⟨123, 2, (.dbg (some "h") (some (.inst 38)))⟩,
    ⟨39, 13, (.elemPtr (.inst 4) (.inst 33))⟩,
    ⟨124, 2, (.dbg (some "c") (some (.inst 39)))⟩,
    ⟨125, 2, (.line 9)⟩,
    ⟨40, 19, (.aggregateInit #[(.inst 39)])⟩,
    ⟨126, 2, (.line 9)⟩,
    ⟨41, 20, (.call (.func "Thread.spawn__anon_0e83ec0d980d" false (some "threads.bump")) #[(.agg 22 #[(.int 9 (16777216 : Int)), (.optNull 23)]), (.inst 40)])⟩,
    ⟨42, 24, (.try (.inst 41) #[⟨43, 25, (.errCode (.inst 41))⟩,
    ⟨127, 2, (.line 7)⟩,
    ⟨44, 8, .alloc⟩,
    ⟨45, 2, (.store (.inst 44) (.int 9 (0 : Int)))⟩,
    ⟨128, 2, (.line 7)⟩,
    ⟨46, 9, (.load (.inst 27))⟩,
    ⟨129, 2, (.line 7)⟩,
    ⟨47, 26, (.bitcast false (.inst 25))⟩,
    ⟨48, 26, (.ptrAdd false (.inst 47) (.int 9 (0 : Int)))⟩,
    ⟨49, 9, (.arith .sub .unchecked (.inst 46) (.int 9 (0 : Int)))⟩,
    ⟨50, 12, (.cmp .le (.inst 46) (.int 9 (4 : Int)))⟩,
    ⟨51, 2, (.block #[⟨52, 10, (.condBr (.inst 50) #[⟨53, 10, (.br 51 .void)⟩] #[⟨54, 10, (.call (.func "debug.FullPanic((function 'defaultPanic')).outOfBounds" true none) #[(.inst 46), (.int 9 (4 : Int))])⟩,
    ⟨55, 10, .unreach⟩])⟩])⟩,
    ⟨56, 28, (.slice (.inst 48) (.inst 49))⟩,
    ⟨57, 9, (.sliceLen (.inst 56))⟩,
    ⟨58, 2, (.block #[⟨59, 10, (.loop #[⟨60, 9, (.load (.inst 44))⟩,
    ⟨61, 2, (.block #[⟨62, 11, (.bitcast false (.inst 60))⟩,
    ⟨63, 11, (.bitcast false (.inst 57))⟩,
    ⟨64, 12, (.cmp .lt (.inst 62) (.inst 63))⟩,
    ⟨65, 10, (.condBr (.inst 64) #[⟨66, 24, (.sliceElemVal (.inst 56) (.inst 60))⟩,
    ⟨130, 2, (.dbg (some "h") (some (.inst 66)))⟩,
    ⟨131, 2, (.line 7)⟩,
    ⟨132, 2, (.line 7)⟩,
    ⟨67, 2, (.call (.func "Thread.join" false none) #[(.inst 66)])⟩,
    ⟨133, 2, (.line 7)⟩,
    ⟨134, 2, (.dbg none none)⟩,
    ⟨68, 10, (.br 61 .void)⟩] #[⟨69, 10, (.br 58 .void)⟩])⟩])⟩,
    ⟨70, 9, (.arith .add .unchecked (.inst 60) (.int 9 (1 : Int)))⟩,
    ⟨71, 2, (.store (.inst 44) (.inst 70))⟩,
    ⟨72, 10, (.repeat 59)⟩])⟩])⟩,
    ⟨135, 2, (.line 9)⟩,
    ⟨73, 31, (.bitcast false (.inst 43))⟩,
    ⟨74, 1, (.wrapErr (.inst 73))⟩,
    ⟨75, 10, (.ret (.inst 74))⟩])⟩,
    ⟨76, 2, (.store (.inst 38) (.inst 42))⟩,
    ⟨136, 2, (.line 10)⟩,
    ⟨77, 9, (.load (.inst 27))⟩,
    ⟨137, 2, (.line 10)⟩,
    ⟨78, 9, (.arith .add .checked (.inst 77) (.int 9 (1 : Int)))⟩,
    ⟨79, 2, (.store (.inst 27) (.inst 78))⟩,
    ⟨138, 2, (.line 11)⟩,
    ⟨139, 2, (.dbg none none)⟩,
    ⟨80, 10, (.br 34 .void)⟩] #[⟨81, 10, (.br 31 .void)⟩])⟩])⟩,
    ⟨82, 9, (.arith .add .unchecked (.inst 33) (.int 9 (1 : Int)))⟩,
    ⟨83, 2, (.store (.inst 29) (.inst 82))⟩,
    ⟨84, 10, (.repeat 32)⟩])⟩])⟩,
    ⟨85, 8, .alloc⟩,
    ⟨86, 2, (.store (.inst 85) (.int 9 (0 : Int)))⟩,
    ⟨140, 2, (.line 12)⟩,
    ⟨87, 2, (.block #[⟨88, 10, (.loop #[⟨89, 9, (.load (.inst 85))⟩,
    ⟨90, 2, (.block #[⟨91, 11, (.bitcast false (.inst 89))⟩,
    ⟨92, 12, (.cmp .lt (.inst 91) (.int 11 (4 : Int)))⟩,
    ⟨93, 10, (.condBr (.inst 92) #[⟨141, 2, (.line 12)⟩,
    ⟨94, 24, (.ptrElemVal (.inst 25) (.inst 89))⟩,
    ⟨142, 2, (.line 12)⟩,
    ⟨95, 2, (.call (.func "Thread.join" false none) #[(.inst 94)])⟩,
    ⟨143, 2, (.line 12)⟩,
    ⟨144, 2, (.dbg none none)⟩,
    ⟨96, 10, (.br 90 .void)⟩] #[⟨97, 10, (.br 87 .void)⟩])⟩])⟩,
    ⟨98, 9, (.arith .add .unchecked (.inst 89) (.int 9 (1 : Int)))⟩,
    ⟨99, 2, (.store (.inst 85) (.inst 98))⟩,
    ⟨100, 10, (.repeat 88)⟩])⟩])⟩,
    ⟨145, 2, (.line 13)⟩,
    ⟨101, 34, (.bitcast false (.inst 1))⟩,
    ⟨146, 2, (.line 13)⟩,
    ⟨102, 0, (.block #[⟨147, 2, (.dbg (some "self") (some (.inst 101)))⟩,
    ⟨148, 2, (.dbg (some "order") (some (.enumTag 35 (5 : Int))))⟩,
    ⟨149, 2, (.line 2)⟩,
    ⟨103, 38, (.fieldPtr (.inst 101) 0)⟩,
    ⟨104, 0, (.atomicLoad (.inst 103) .seqCst)⟩,
    ⟨150, 2, (.line 2)⟩,
    ⟨105, 10, (.br 102 (.inst 104))⟩])⟩,
    ⟨151, 2, (.line 13)⟩,
    ⟨106, 1, (.wrapErrPayload (.inst 102))⟩,
    ⟨107, 10, (.ret (.inst 106))⟩] := rfl
theorem air_parallelCounter_types : air_parallelCounter.types = #[(.int false 32), (.errorUnion 31 0), .void, (.ptr "one" false 4), (.struct "atomic.Value(u32)" "extern" #[("raw", 0)]), (.other "fn (u32) atomic.Value(u32)"), (.ptr "one" false 7), (.array 4 39 false), (.ptr "one" false 9), (.int false 64), .noreturn, (.int false 64), .bool, (.ptr "one" false 39), (.ptr "one" false 3), (.ptr "one" false 0), (.ptr "one" false 17), (.array 4 24 false), (.ptr "one" false 24), (.tuple #[13]), (.errorUnion 25 24), (.other "fn (Thread.SpawnConfig, struct { *threads.CounterCtx }) error{LockedMemoryLimitExceeded,OutOfMemory,SystemResources,ThreadQuotaExceeded,Unexpected}!Thread"), (.struct "Thread.SpawnConfig" "auto" #[("stack_size", 9), ("allocator", 23)]), (.optional 40), .thread, (.errorSet (some #["LockedMemoryLimitExceeded", "OutOfMemory", "SystemResources", "ThreadQuotaExceeded", "Unexpected"])), (.ptr "many" false 24), (.other "fn (usize, usize) noreturn"), (.ptr "slice" false 24), (.ptr "one" true 24), (.other "fn (Thread) void"), (.errorSet (some #["LockedMemoryLimitExceeded", "OutOfMemory", "SystemResources", "ThreadQuotaExceeded", "Unexpected"])), (.ptr "one" false 18), (.ptr "one" true 18), (.ptr "one" true 4), (.enum "builtin.AtomicOrder" 42 true #[("unordered", (0 : Int)), ("monotonic", (1 : Int)), ("acquire", (2 : Int)), ("release", (3 : Int)), ("acq_rel", (4 : Int)), ("seq_cst", (5 : Int))]), (.ptr "one" false 34), (.ptr "one" true 34), (.ptr "one" true 0), (.struct "threads.CounterCtx" "auto" #[("counter", 3), ("n", 0)]), (.struct "mem.Allocator" "auto" #[("ptr", 43), ("vtable", 44)]), (.struct "Thread.PosixThreadImpl" "auto" #[("handle", 45)]), (.int false 3), (.ptr "one" false 46), (.ptr "one" true 47), (.ptr "one" false 48), (.opaque "anyopaque"), (.struct "mem.Allocator.VTable" "auto" #[("alloc", 49), ("resize", 50), ("remap", 51), ("free", 52)]), (.opaque "c.pthread_t__opaque_1"), (.ptr "one" true 53), (.ptr "one" true 54), (.ptr "one" true 55), (.ptr "one" true 56), (.other "fn (*anyopaque, usize, mem.Alignment, usize) ?[*]u8"), (.other "fn (*anyopaque, []u8, mem.Alignment, usize, usize) bool"), (.other "fn (*anyopaque, []u8, mem.Alignment, usize, usize) ?[*]u8"), (.other "fn (*anyopaque, []u8, mem.Alignment, usize) void")] := rfl
theorem air_parallelCounter_layouts : air_parallelCounter.layouts = #[{ size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 64), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 32), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 16), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 32), align := (some 8), offsets := #[0, 8], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 24), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 2), align := (some 2), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 16), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 2), align := (some 2), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 16), align := (some 8), offsets := #[0, 8], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 16), align := (some 8), offsets := #[0, 8], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 1), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 1), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 32), align := (some 8), offsets := #[0, 8, 16, 24], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_parallelCounter_params : air_parallelCounter.params = #[0] := rfl
theorem air_parallelCounter_abiCalls : air_parallelCounter.abiCalls = #[] := (rfl)
theorem air_parallelCounter_ioModel : air_parallelCounter.ioModel = .std := rfl
attribute [local air_sem] air_parallelCounter_name air_parallelCounter_dialect air_parallelCounter_body air_parallelCounter_types air_parallelCounter_layouts air_parallelCounter_params air_parallelCounter_abiCalls air_parallelCounter_ioModel

theorem air_parallelCounter_typed4 (n : Nat) : Typed air_parallelCounter (n + 2) 4 struct_atomic'Value!40!u32!41!.enc struct_atomic'Value!40!u32!41!.dec :=
  ((Typed.struct (f := air_parallelCounter) (n := n + 1) (t := 4) (toFields := (fun v : struct_atomic'Value!40!u32!41! => (v.raw))) (ofFields := (fun t : (BitVec 32) => ({ raw := t } : struct_atomic'Value!40!u32!41!))) (fields := #[("raw", 0)]) rfl rfl (fun _ => rfl) (TypedFields.last (Typed.int (f := air_parallelCounter) (n := n + 0) (t := 0) (s := false) (w := 32) rfl))) : _)
theorem air_parallelCounter_stored4 (n : Nat) :
    Stored air_parallelCounter.noBody (n + 2) 4 struct_atomic'Value!40!u32!41!.enc (inferInstance : Zig.Enc struct_atomic'Value!40!u32!41!) :=
  ((Stored.struct (f := air_parallelCounter.noBody) (n := n + 1) (t := 4) (toFields := (fun v : struct_atomic'Value!40!u32!41! => (v.raw))) (ofFields := (fun t : (BitVec 32) => ({ raw := t } : struct_atomic'Value!40!u32!41!))) (fields := #[("raw", 0)]) (l := { size := (some 4), align := (some 4), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }) rfl rfl rfl rfl rfl rfl (fun _ => rfl) (StoredFields.last (Stored.int (f := air_parallelCounter.noBody) (n := n + 0) (t := 0) (s := false) (w := 32) rfl rfl))) : _)
theorem air_parallelCounter_store4 (p : Zig.Ptr) (al : Nat) (w : Value) (h : Encodes struct_atomic'Value!40!u32!41!.enc struct_atomic'Value!40!u32!41!.dec w) :
    storeEnc air_parallelCounter (some 4) p al w = Zig.store al p (struct_atomic'Value!40!u32!41!.dec w) :=
  Stored.storeEnc (air_parallelCounter_stored4 56) (encFor_dict rfl rfl rfl) (air_parallelCounter_typed4 56) p al h
theorem air_parallelCounter_storeUndef4 (p : Zig.Ptr) (al : Nat) : storeUndefEnc air_parallelCounter 4 p al = Zig.storeUndef struct_atomic'Value!40!u32!41! al p :=
  Stored.storeUndefEnc (air_parallelCounter_stored4 56) (encFor_dict rfl rfl rfl) p al
theorem air_parallelCounter_dec7 (v : (Vector (struct_threads'CounterCtx) 4)) : (Value.toArr 4 struct_threads'CounterCtx.dec (Value.ofArr struct_threads'CounterCtx.enc v)) = v :=
  toArr_ofArr (fun _ => by first | rfl | simp only [air_sem]) v
attribute [local air_sem ↓] air_parallelCounter_dec7
theorem air_parallelCounter_typed7 (n : Nat) : Typed air_parallelCounter (n + 3) 7 (Value.ofArr (n := 4) struct_threads'CounterCtx.enc) (Value.toArr 4 struct_threads'CounterCtx.dec) :=
  ((Typed.array (f := air_parallelCounter) (m := n + 2) (t := 7) rfl rfl (Typed.struct (f := air_parallelCounter) (n := n + 1) (t := 39) (toFields := (fun v : struct_threads'CounterCtx => (v.counter, v.n))) (ofFields := (fun t : (Zig.Ptr) × (BitVec 32) => ({ counter := t.1, n := t.2 } : struct_threads'CounterCtx))) (fields := #[("counter", 3), ("n", 0)]) rfl rfl (fun _ => rfl) (TypedFields.cons (Typed.ptr (f := air_parallelCounter) (n := n + 0) (t := 3) rfl (by decide)) (TypedFields.last (Typed.int (f := air_parallelCounter) (n := n + 0) (t := 0) (s := false) (w := 32) rfl))))) : _)
theorem air_parallelCounter_stored7 (n : Nat) :
    Stored air_parallelCounter.noBody (n + 3) 7 (Value.ofArr (n := 4) struct_threads'CounterCtx.enc) (inferInstance : Zig.Enc (Vector (struct_threads'CounterCtx) 4)) :=
  ((Stored.array (f := air_parallelCounter.noBody) (m := n + 2) (t := 7) rfl rfl (Stored.struct (f := air_parallelCounter.noBody) (n := n + 1) (t := 39) (toFields := (fun v : struct_threads'CounterCtx => (v.counter, v.n))) (ofFields := (fun t : (Zig.Ptr) × (BitVec 32) => ({ counter := t.1, n := t.2 } : struct_threads'CounterCtx))) (fields := #[("counter", 3), ("n", 0)]) (l := { size := (some 16), align := (some 8), offsets := #[0, 8], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }) rfl rfl rfl rfl rfl rfl (fun _ => rfl) (StoredFields.cons (Stored.ptr (f := air_parallelCounter.noBody) (n := n + 0) (t := 3) rfl rfl) (StoredFields.last (Stored.int (f := air_parallelCounter.noBody) (n := n + 0) (t := 0) (s := false) (w := 32) rfl rfl))))) : _)
theorem air_parallelCounter_store7 (p : Zig.Ptr) (al : Nat) (w : Value) (h : Encodes (Value.ofArr (n := 4) struct_threads'CounterCtx.enc) (Value.toArr 4 struct_threads'CounterCtx.dec) w) :
    storeEnc air_parallelCounter (some 7) p al w = Zig.store al p ((Value.toArr 4 struct_threads'CounterCtx.dec) w) :=
  Stored.storeEnc (air_parallelCounter_stored7 55) (encFor_dict rfl rfl rfl) (air_parallelCounter_typed7 55) p al h
theorem air_parallelCounter_storeUndef7 (p : Zig.Ptr) (al : Nat) : storeUndefEnc air_parallelCounter 7 p al = Zig.storeUndef (Vector (struct_threads'CounterCtx) 4) al p :=
  Stored.storeUndefEnc (air_parallelCounter_stored7 55) (encFor_dict rfl rfl rfl) p al
theorem air_parallelCounter_dec17 (v : (Vector (Zig.ThreadId) 4)) : (Value.toArr 4 Value.toThread (Value.ofArr (fun tid => Value.handle (.thread tid)) v)) = v :=
  toArr_ofArr (fun _ => by first | rfl | simp only [air_sem]) v
attribute [local air_sem ↓] air_parallelCounter_dec17
theorem air_parallelCounter_typed17 (n : Nat) : Typed air_parallelCounter (n + 2) 17 (Value.ofArr (n := 4) (fun tid => Value.handle (.thread tid))) (Value.toArr 4 Value.toThread) :=
  ((Typed.array (f := air_parallelCounter) (m := n + 1) (t := 17) rfl rfl (Typed.thread (f := air_parallelCounter) (n := n + 0) (t := 24) rfl)) : _)
theorem air_parallelCounter_stored17 (n : Nat) :
    Stored air_parallelCounter.noBody (n + 2) 17 (Value.ofArr (n := 4) (fun tid => Value.handle (.thread tid))) (inferInstance : Zig.Enc (Vector (Zig.ThreadId) 4)) :=
  ((Stored.array (f := air_parallelCounter.noBody) (m := n + 1) (t := 17) rfl rfl (Stored.thread (f := air_parallelCounter.noBody) (n := n + 0) (t := 24) rfl rfl rfl)) : _)
theorem air_parallelCounter_store17 (p : Zig.Ptr) (al : Nat) (w : Value) (h : Encodes (Value.ofArr (n := 4) (fun tid => Value.handle (.thread tid))) (Value.toArr 4 Value.toThread) w) :
    storeEnc air_parallelCounter (some 17) p al w = Zig.store al p ((Value.toArr 4 Value.toThread) w) :=
  Stored.storeEnc (air_parallelCounter_stored17 56) (encFor_dict rfl rfl rfl) (air_parallelCounter_typed17 56) p al h
theorem air_parallelCounter_storeUndef17 (p : Zig.Ptr) (al : Nat) : storeUndefEnc air_parallelCounter 17 p al = Zig.storeUndef (Vector (Zig.ThreadId) 4) al p :=
  Stored.storeUndefEnc (air_parallelCounter_stored17 56) (encFor_dict rfl rfl rfl) p al
theorem air_parallelCounter_typed24 (n : Nat) : Typed air_parallelCounter (n + 1) 24 (fun tid => Value.handle (.thread tid)) Value.toThread :=
  ((Typed.thread (f := air_parallelCounter) (n := n + 0) (t := 24) rfl) : _)
theorem air_parallelCounter_stored24 (n : Nat) :
    Stored air_parallelCounter.noBody (n + 1) 24 (fun tid => Value.handle (.thread tid)) (inferInstance : Zig.Enc Zig.ThreadId) :=
  ((Stored.thread (f := air_parallelCounter.noBody) (n := n + 0) (t := 24) rfl rfl rfl) : _)
theorem air_parallelCounter_load24 (p : Zig.Ptr) (al : Nat) : loadEnc air_parallelCounter 24 p al = (fun v => (fun tid => Value.handle (.thread tid)) v) <$> Zig.load Zig.ThreadId al p :=
  Stored.loadEnc (air_parallelCounter_stored24 57) (encFor_handle rfl rfl rfl) p al
theorem air_parallelCounter_store24 (p : Zig.Ptr) (al : Nat) (w : Value) (h : Encodes (fun tid => Value.handle (.thread tid)) Value.toThread w) :
    storeEnc air_parallelCounter (some 24) p al w = Zig.store al p (Value.toThread w) :=
  Stored.storeEnc (air_parallelCounter_stored24 57) (encFor_handle rfl rfl rfl) (air_parallelCounter_typed24 57) p al h
theorem air_parallelCounter_storeUndef24 (p : Zig.Ptr) (al : Nat) : storeUndefEnc air_parallelCounter 24 p al = Zig.storeUndef Zig.ThreadId al p :=
  Stored.storeUndefEnc (air_parallelCounter_stored24 57) (encFor_handle rfl rfl rfl) p al
attribute [local air_sem ↓] air_parallelCounter_store4 air_parallelCounter_storeUndef4 air_parallelCounter_store7 air_parallelCounter_storeUndef7 air_parallelCounter_store17 air_parallelCounter_storeUndef17 air_parallelCounter_load24 air_parallelCounter_store24 air_parallelCounter_storeUndef24

theorem air_parallelCounter_slots : slotsOf air_parallelCounter = [(1, 4, 4), (4, 64, 8), (25, 32, 8)] := slotsOf_flat 10 (by decide +kernel)
theorem air_parallelCounter_reg1 : regAlloc air_parallelCounter 1 3 = false := regAlloc_flat 10 (by decide +kernel)
theorem air_parallelCounter_copy1 : copyAlloc air_parallelCounter 1 3 = false := copyAlloc_flat 10 (by decide +kernel)
theorem air_parallelCounter_reg4 : regAlloc air_parallelCounter 4 6 = false := regAlloc_flat 10 (by decide +kernel)
theorem air_parallelCounter_copy4 : copyAlloc air_parallelCounter 4 6 = false := copyAlloc_flat 10 (by decide +kernel)
theorem air_parallelCounter_reg6 : regAlloc air_parallelCounter 6 8 = true := regAlloc_flat 10 (by decide +kernel)
theorem air_parallelCounter_reg25 : regAlloc air_parallelCounter 25 16 = false := regAlloc_flat 10 (by decide +kernel)
theorem air_parallelCounter_copy25 : copyAlloc air_parallelCounter 25 16 = false := copyAlloc_flat 10 (by decide +kernel)
theorem air_parallelCounter_reg27 : regAlloc air_parallelCounter 27 8 = true := regAlloc_flat 10 (by decide +kernel)
theorem air_parallelCounter_reg29 : regAlloc air_parallelCounter 29 8 = true := regAlloc_flat 10 (by decide +kernel)
theorem air_parallelCounter_reg44 : regAlloc air_parallelCounter 44 8 = true := regAlloc_flat 10 (by decide +kernel)
theorem air_parallelCounter_reg85 : regAlloc air_parallelCounter 85 8 = true := regAlloc_flat 10 (by decide +kernel)
attribute [local air_sem ↓] air_parallelCounter_slots air_parallelCounter_reg1 air_parallelCounter_copy1 air_parallelCounter_reg4 air_parallelCounter_copy4 air_parallelCounter_reg6 air_parallelCounter_reg25 air_parallelCounter_copy25 air_parallelCounter_reg27 air_parallelCounter_reg29 air_parallelCounter_reg44 air_parallelCounter_reg85
attribute [local air_sem] air_parallelCounter_reg1 air_parallelCounter_copy1 air_parallelCounter_reg4 air_parallelCounter_copy4 air_parallelCounter_reg6 air_parallelCounter_reg25 air_parallelCounter_copy25 air_parallelCounter_reg27 air_parallelCounter_reg29 air_parallelCounter_reg44 air_parallelCounter_reg85

theorem air_race_name : air_race.name = "threads.race" := rfl
theorem air_race_dialect : air_race.dialect = { version := Air2Lean.ZigVersion.v0_16_0, arch := "aarch64", os := "macos", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["aes", "aggressive_fma", "alternate_sextload_cvt_f32_pattern", "altnzcv", "am", "arith_bcc_fusion", "arith_cbz_fusion", "ccdp", "ccidx", "ccpp", "complxnum", "contextidr_el2", "crc", "disable_latency_sched_heuristic", "dit", "dotprod", "el2vmsa", "el3", "flagm", "fp16fml", "fp_armv8", "fptoint", "fullfp16", "fuse_address", "fuse_aes", "fuse_arith_logic", "fuse_crypto_eor", "fuse_csel", "fuse_literals", "jsconv", "lor", "lse", "lse2", "mpam", "neon", "nv", "pan", "pan_rwv", "pauth", "perfmon", "predres", "ras", "rcpc", "rcpc_immo", "rdm", "sb", "sel2", "sha2", "sha3", "specrestrict", "ssbs", "store_pair_suppress", "tlb_rmi", "tracev8_4", "uaops", "v8_1a", "v8_2a", "v8_3a", "v8_4a", "v8a", "vh", "zcm_fpr64", "zcm_gpr64", "zcz", "zcz_gp"], linkLibc := (some true), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_race_body : air_race.body =
  #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 0, (.arg 1)⟩,
    ⟨34, 2, (.line 2)⟩,
    ⟨2, 3, .alloc⟩,
    ⟨3, 2, (.store (.inst 2) (.int 0 (0 : Int)))⟩,
    ⟨35, 2, (.dbg (some "flag") (some (.inst 2)))⟩,
    ⟨36, 2, (.line 3)⟩,
    ⟨4, 4, .alloc⟩,
    ⟨5, 5, (.fieldPtr (.inst 4) 0)⟩,
    ⟨6, 2, (.store (.inst 5) (.inst 2))⟩,
    ⟨7, 3, (.fieldPtr (.inst 4) 1)⟩,
    ⟨8, 2, (.store (.inst 7) (.inst 0))⟩,
    ⟨37, 2, (.dbg (some "c1") (some (.inst 4)))⟩,
    ⟨38, 2, (.line 4)⟩,
    ⟨9, 4, .alloc⟩,
    ⟨10, 5, (.fieldPtr (.inst 9) 0)⟩,
    ⟨11, 2, (.store (.inst 10) (.inst 2))⟩,
    ⟨12, 3, (.fieldPtr (.inst 9) 1)⟩,
    ⟨13, 2, (.store (.inst 12) (.inst 1))⟩,
    ⟨39, 2, (.dbg (some "c2") (some (.inst 9)))⟩,
    ⟨40, 2, (.line 5)⟩,
    ⟨14, 6, (.aggregateInit #[(.inst 4)])⟩,
    ⟨41, 2, (.line 5)⟩,
    ⟨15, 7, (.call (.func "Thread.spawn__anon_38b097f79758" false (some "threads.writeFlag")) #[(.agg 9 #[(.int 10 (16777216 : Int)), (.optNull 11)]), (.inst 14)])⟩,
    ⟨16, 12, (.try (.inst 15) #[⟨17, 13, (.errCode (.inst 15))⟩,
    ⟨42, 2, (.line 5)⟩,
    ⟨18, 14, (.bitcast false (.inst 17))⟩,
    ⟨19, 1, (.wrapErr (.inst 18))⟩,
    ⟨20, 15, (.ret (.inst 19))⟩])⟩,
    ⟨43, 2, (.dbg (some "h1") (some (.inst 16)))⟩,
    ⟨44, 2, (.line 7)⟩,
    ⟨21, 6, (.aggregateInit #[(.inst 9)])⟩,
    ⟨45, 2, (.line 7)⟩,
    ⟨22, 7, (.call (.func "Thread.spawn__anon_38b097f79758" false (some "threads.writeFlag")) #[(.agg 9 #[(.int 10 (16777216 : Int)), (.optNull 11)]), (.inst 21)])⟩,
    ⟨23, 12, (.try (.inst 22) #[⟨24, 13, (.errCode (.inst 22))⟩,
    ⟨46, 2, (.line 6)⟩,
    ⟨47, 2, (.line 6)⟩,
    ⟨25, 2, (.call (.func "Thread.join" false none) #[(.inst 16)])⟩,
    ⟨48, 2, (.line 7)⟩,
    ⟨26, 14, (.bitcast false (.inst 24))⟩,
    ⟨27, 1, (.wrapErr (.inst 26))⟩,
    ⟨28, 15, (.ret (.inst 27))⟩])⟩,
    ⟨49, 2, (.dbg (some "h2") (some (.inst 23)))⟩,
    ⟨50, 2, (.line 8)⟩,
    ⟨51, 2, (.line 8)⟩,
    ⟨29, 2, (.call (.func "Thread.join" false none) #[(.inst 16)])⟩,
    ⟨52, 2, (.line 9)⟩,
    ⟨53, 2, (.line 9)⟩,
    ⟨30, 2, (.call (.func "Thread.join" false none) #[(.inst 23)])⟩,
    ⟨54, 2, (.line 10)⟩,
    ⟨31, 0, (.load (.inst 2))⟩,
    ⟨55, 2, (.line 10)⟩,
    ⟨32, 1, (.wrapErrPayload (.inst 31))⟩,
    ⟨33, 15, (.ret (.inst 32))⟩] := rfl
theorem air_race_types : air_race.types = #[(.int false 32), (.errorUnion 14 0), .void, (.ptr "one" false 0), (.ptr "one" false 19), (.ptr "one" false 3), (.tuple #[4]), (.errorUnion 13 12), (.other "fn (Thread.SpawnConfig, struct { *threads.RaceCtx }) error{LockedMemoryLimitExceeded,OutOfMemory,SystemResources,ThreadQuotaExceeded,Unexpected}!Thread"), (.struct "Thread.SpawnConfig" "auto" #[("stack_size", 10), ("allocator", 11)]), (.int false 64), (.optional 20), .thread, (.errorSet (some #["LockedMemoryLimitExceeded", "OutOfMemory", "SystemResources", "ThreadQuotaExceeded", "Unexpected"])), (.errorSet (some #["LockedMemoryLimitExceeded", "OutOfMemory", "SystemResources", "ThreadQuotaExceeded", "Unexpected"])), .noreturn, (.ptr "one" false 12), (.ptr "one" true 12), (.other "fn (Thread) void"), (.struct "threads.RaceCtx" "auto" #[("flag", 3), ("val", 0)]), (.struct "mem.Allocator" "auto" #[("ptr", 22), ("vtable", 23)]), (.struct "Thread.PosixThreadImpl" "auto" #[("handle", 24)]), (.ptr "one" false 25), (.ptr "one" true 26), (.ptr "one" false 27), (.opaque "anyopaque"), (.struct "mem.Allocator.VTable" "auto" #[("alloc", 28), ("resize", 29), ("remap", 30), ("free", 31)]), (.opaque "c.pthread_t__opaque_1"), (.ptr "one" true 32), (.ptr "one" true 33), (.ptr "one" true 34), (.ptr "one" true 35), (.other "fn (*anyopaque, usize, mem.Alignment, usize) ?[*]u8"), (.other "fn (*anyopaque, []u8, mem.Alignment, usize, usize) bool"), (.other "fn (*anyopaque, []u8, mem.Alignment, usize, usize) ?[*]u8"), (.other "fn (*anyopaque, []u8, mem.Alignment, usize) void")] := rfl
theorem air_race_layouts : air_race.layouts = #[{ size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 16), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 32), align := (some 8), offsets := #[0, 8], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 24), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 2), align := (some 2), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 2), align := (some 2), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 16), align := (some 8), offsets := #[0, 8], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 16), align := (some 8), offsets := #[0, 8], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 1), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 1), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 32), align := (some 8), offsets := #[0, 8, 16, 24], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_race_params : air_race.params = #[0, 0] := rfl
theorem air_race_abiCalls : air_race.abiCalls = #[] := (rfl)
theorem air_race_ioModel : air_race.ioModel = .std := rfl
attribute [local air_sem] air_race_name air_race_dialect air_race_body air_race_types air_race_layouts air_race_params air_race_abiCalls air_race_ioModel


theorem air_race_slots : slotsOf air_race = [(2, 4, 4), (4, 16, 8), (9, 16, 8)] := slotsOf_flat 2 (by decide +kernel)
theorem air_race_reg2 : regAlloc air_race 2 3 = false := regAlloc_flat 2 (by decide +kernel)
theorem air_race_copy2 : copyAlloc air_race 2 3 = false := copyAlloc_flat 2 (by decide +kernel)
theorem air_race_reg4 : regAlloc air_race 4 4 = false := regAlloc_flat 2 (by decide +kernel)
theorem air_race_copy4 : copyAlloc air_race 4 4 = false := copyAlloc_flat 2 (by decide +kernel)
theorem air_race_reg9 : regAlloc air_race 9 4 = false := regAlloc_flat 2 (by decide +kernel)
theorem air_race_copy9 : copyAlloc air_race 9 4 = false := copyAlloc_flat 2 (by decide +kernel)
attribute [local air_sem ↓] air_race_slots air_race_reg2 air_race_copy2 air_race_reg4 air_race_copy4 air_race_reg9 air_race_copy9
attribute [local air_sem] air_race_reg2 air_race_copy2 air_race_reg4 air_race_copy4 air_race_reg9 air_race_copy9

theorem air_swapFlag_slots : slotsOf air_swapFlag = [] := slotsOf_flat 2 (by decide +kernel)
attribute [local air_sem ↓] air_swapFlag_slots

theorem air_writeFlag_slots : slotsOf air_writeFlag = [] := slotsOf_flat 1 (by decide +kernel)
attribute [local air_sem ↓] air_writeFlag_slots

theorem air_xchgRace_name : air_xchgRace.name = "threads.xchgRace" := rfl
theorem air_xchgRace_dialect : air_xchgRace.dialect = { version := Air2Lean.ZigVersion.v0_16_0, arch := "aarch64", os := "macos", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["aes", "aggressive_fma", "alternate_sextload_cvt_f32_pattern", "altnzcv", "am", "arith_bcc_fusion", "arith_cbz_fusion", "ccdp", "ccidx", "ccpp", "complxnum", "contextidr_el2", "crc", "disable_latency_sched_heuristic", "dit", "dotprod", "el2vmsa", "el3", "flagm", "fp16fml", "fp_armv8", "fptoint", "fullfp16", "fuse_address", "fuse_aes", "fuse_arith_logic", "fuse_crypto_eor", "fuse_csel", "fuse_literals", "jsconv", "lor", "lse", "lse2", "mpam", "neon", "nv", "pan", "pan_rwv", "pauth", "perfmon", "predres", "ras", "rcpc", "rcpc_immo", "rdm", "sb", "sel2", "sha2", "sha3", "specrestrict", "ssbs", "store_pair_suppress", "tlb_rmi", "tracev8_4", "uaops", "v8_1a", "v8_2a", "v8_3a", "v8_4a", "v8a", "vh", "zcm_fpr64", "zcm_gpr64", "zcz", "zcz_gp"], linkLibc := (some true), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_xchgRace_body : air_xchgRace.body =
  #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 0, (.arg 1)⟩,
    ⟨39, 2, (.line 2)⟩,
    ⟨2, 3, .alloc⟩,
    ⟨40, 2, (.line 2)⟩,
    ⟨3, 4, (.call (.func "atomic.Value(u32).init" false none) #[(.int 0 (0 : Int))])⟩,
    ⟨4, 2, (.store (.inst 2) (.inst 3))⟩,
    ⟨41, 2, (.dbg (some "flag") (some (.inst 2)))⟩,
    ⟨42, 2, (.line 3)⟩,
    ⟨5, 6, .alloc⟩,
    ⟨6, 7, (.fieldPtr (.inst 5) 0)⟩,
    ⟨7, 2, (.store (.inst 6) (.inst 2))⟩,
    ⟨8, 8, (.fieldPtr (.inst 5) 1)⟩,
    ⟨9, 2, (.store (.inst 8) (.inst 0))⟩,
    ⟨43, 2, (.dbg (some "c1") (some (.inst 5)))⟩,
    ⟨44, 2, (.line 4)⟩,
    ⟨10, 6, .alloc⟩,
    ⟨11, 7, (.fieldPtr (.inst 10) 0)⟩,
    ⟨12, 2, (.store (.inst 11) (.inst 2))⟩,
    ⟨13, 8, (.fieldPtr (.inst 10) 1)⟩,
    ⟨14, 2, (.store (.inst 13) (.inst 1))⟩,
    ⟨45, 2, (.dbg (some "c2") (some (.inst 10)))⟩,
    ⟨46, 2, (.line 5)⟩,
    ⟨15, 9, (.aggregateInit #[(.inst 5)])⟩,
    ⟨47, 2, (.line 5)⟩,
    ⟨16, 10, (.call (.func "Thread.spawn__anon_5f7c1be7b058" false (some "threads.swapFlag")) #[(.agg 12 #[(.int 13 (16777216 : Int)), (.optNull 14)]), (.inst 15)])⟩,
    ⟨17, 15, (.try (.inst 16) #[⟨18, 16, (.errCode (.inst 16))⟩,
    ⟨48, 2, (.line 5)⟩,
    ⟨19, 17, (.bitcast false (.inst 18))⟩,
    ⟨20, 1, (.wrapErr (.inst 19))⟩,
    ⟨21, 18, (.ret (.inst 20))⟩])⟩,
    ⟨49, 2, (.dbg (some "h1") (some (.inst 17)))⟩,
    ⟨50, 2, (.line 7)⟩,
    ⟨22, 9, (.aggregateInit #[(.inst 10)])⟩,
    ⟨51, 2, (.line 7)⟩,
    ⟨23, 10, (.call (.func "Thread.spawn__anon_5f7c1be7b058" false (some "threads.swapFlag")) #[(.agg 12 #[(.int 13 (16777216 : Int)), (.optNull 14)]), (.inst 22)])⟩,
    ⟨24, 15, (.try (.inst 23) #[⟨25, 16, (.errCode (.inst 23))⟩,
    ⟨52, 2, (.line 6)⟩,
    ⟨53, 2, (.line 6)⟩,
    ⟨26, 2, (.call (.func "Thread.join" false none) #[(.inst 17)])⟩,
    ⟨54, 2, (.line 7)⟩,
    ⟨27, 17, (.bitcast false (.inst 25))⟩,
    ⟨28, 1, (.wrapErr (.inst 27))⟩,
    ⟨29, 18, (.ret (.inst 28))⟩])⟩,
    ⟨55, 2, (.dbg (some "h2") (some (.inst 24)))⟩,
    ⟨56, 2, (.line 8)⟩,
    ⟨57, 2, (.line 8)⟩,
    ⟨30, 2, (.call (.func "Thread.join" false none) #[(.inst 17)])⟩,
    ⟨58, 2, (.line 9)⟩,
    ⟨59, 2, (.line 9)⟩,
    ⟨31, 2, (.call (.func "Thread.join" false none) #[(.inst 24)])⟩,
    ⟨60, 2, (.line 10)⟩,
    ⟨32, 22, (.bitcast false (.inst 2))⟩,
    ⟨61, 2, (.line 10)⟩,
    ⟨33, 0, (.block #[⟨62, 2, (.dbg (some "self") (some (.inst 32)))⟩,
    ⟨63, 2, (.dbg (some "order") (some (.enumTag 23 (5 : Int))))⟩,
    ⟨64, 2, (.line 2)⟩,
    ⟨34, 26, (.fieldPtr (.inst 32) 0)⟩,
    ⟨35, 0, (.atomicLoad (.inst 34) .seqCst)⟩,
    ⟨65, 2, (.line 2)⟩,
    ⟨36, 18, (.br 33 (.inst 35))⟩])⟩,
    ⟨66, 2, (.line 10)⟩,
    ⟨37, 1, (.wrapErrPayload (.inst 33))⟩,
    ⟨38, 18, (.ret (.inst 37))⟩] := rfl
theorem air_xchgRace_types : air_xchgRace.types = #[(.int false 32), (.errorUnion 17 0), .void, (.ptr "one" false 4), (.struct "atomic.Value(u32)" "extern" #[("raw", 0)]), (.other "fn (u32) atomic.Value(u32)"), (.ptr "one" false 27), (.ptr "one" false 3), (.ptr "one" false 0), (.tuple #[6]), (.errorUnion 16 15), (.other "fn (Thread.SpawnConfig, struct { *threads.SwapCtx }) error{LockedMemoryLimitExceeded,OutOfMemory,SystemResources,ThreadQuotaExceeded,Unexpected}!Thread"), (.struct "Thread.SpawnConfig" "auto" #[("stack_size", 13), ("allocator", 14)]), (.int false 64), (.optional 28), .thread, (.errorSet (some #["LockedMemoryLimitExceeded", "OutOfMemory", "SystemResources", "ThreadQuotaExceeded", "Unexpected"])), (.errorSet (some #["LockedMemoryLimitExceeded", "OutOfMemory", "SystemResources", "ThreadQuotaExceeded", "Unexpected"])), .noreturn, (.ptr "one" false 15), (.ptr "one" true 15), (.other "fn (Thread) void"), (.ptr "one" true 4), (.enum "builtin.AtomicOrder" 30 true #[("unordered", (0 : Int)), ("monotonic", (1 : Int)), ("acquire", (2 : Int)), ("release", (3 : Int)), ("acq_rel", (4 : Int)), ("seq_cst", (5 : Int))]), (.ptr "one" false 22), (.ptr "one" true 22), (.ptr "one" true 0), (.struct "threads.SwapCtx" "auto" #[("flag", 3), ("val", 0)]), (.struct "mem.Allocator" "auto" #[("ptr", 31), ("vtable", 32)]), (.struct "Thread.PosixThreadImpl" "auto" #[("handle", 33)]), (.int false 3), (.ptr "one" false 34), (.ptr "one" true 35), (.ptr "one" false 36), (.opaque "anyopaque"), (.struct "mem.Allocator.VTable" "auto" #[("alloc", 37), ("resize", 38), ("remap", 39), ("free", 40)]), (.opaque "c.pthread_t__opaque_1"), (.ptr "one" true 41), (.ptr "one" true 42), (.ptr "one" true 43), (.ptr "one" true 44), (.other "fn (*anyopaque, usize, mem.Alignment, usize) ?[*]u8"), (.other "fn (*anyopaque, []u8, mem.Alignment, usize, usize) bool"), (.other "fn (*anyopaque, []u8, mem.Alignment, usize, usize) ?[*]u8"), (.other "fn (*anyopaque, []u8, mem.Alignment, usize) void")] := rfl
theorem air_xchgRace_layouts : air_xchgRace.layouts = #[{ size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 16), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 32), align := (some 8), offsets := #[0, 8], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 24), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 2), align := (some 2), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 2), align := (some 2), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 16), align := (some 8), offsets := #[0, 8], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 16), align := (some 8), offsets := #[0, 8], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 1), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 1), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 32), align := (some 8), offsets := #[0, 8, 16, 24], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_xchgRace_params : air_xchgRace.params = #[0, 0] := rfl
theorem air_xchgRace_abiCalls : air_xchgRace.abiCalls = #[] := (rfl)
theorem air_xchgRace_ioModel : air_xchgRace.ioModel = .std := rfl
attribute [local air_sem] air_xchgRace_name air_xchgRace_dialect air_xchgRace_body air_xchgRace_types air_xchgRace_layouts air_xchgRace_params air_xchgRace_abiCalls air_xchgRace_ioModel

theorem air_xchgRace_typed4 (n : Nat) : Typed air_xchgRace (n + 2) 4 struct_atomic'Value!40!u32!41!.enc struct_atomic'Value!40!u32!41!.dec :=
  ((Typed.struct (f := air_xchgRace) (n := n + 1) (t := 4) (toFields := (fun v : struct_atomic'Value!40!u32!41! => (v.raw))) (ofFields := (fun t : (BitVec 32) => ({ raw := t } : struct_atomic'Value!40!u32!41!))) (fields := #[("raw", 0)]) rfl rfl (fun _ => rfl) (TypedFields.last (Typed.int (f := air_xchgRace) (n := n + 0) (t := 0) (s := false) (w := 32) rfl))) : _)
theorem air_xchgRace_stored4 (n : Nat) :
    Stored air_xchgRace.noBody (n + 2) 4 struct_atomic'Value!40!u32!41!.enc (inferInstance : Zig.Enc struct_atomic'Value!40!u32!41!) :=
  ((Stored.struct (f := air_xchgRace.noBody) (n := n + 1) (t := 4) (toFields := (fun v : struct_atomic'Value!40!u32!41! => (v.raw))) (ofFields := (fun t : (BitVec 32) => ({ raw := t } : struct_atomic'Value!40!u32!41!))) (fields := #[("raw", 0)]) (l := { size := (some 4), align := (some 4), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }) rfl rfl rfl rfl rfl rfl (fun _ => rfl) (StoredFields.last (Stored.int (f := air_xchgRace.noBody) (n := n + 0) (t := 0) (s := false) (w := 32) rfl rfl))) : _)
theorem air_xchgRace_store4 (p : Zig.Ptr) (al : Nat) (w : Value) (h : Encodes struct_atomic'Value!40!u32!41!.enc struct_atomic'Value!40!u32!41!.dec w) :
    storeEnc air_xchgRace (some 4) p al w = Zig.store al p (struct_atomic'Value!40!u32!41!.dec w) :=
  Stored.storeEnc (air_xchgRace_stored4 44) (encFor_dict rfl rfl rfl) (air_xchgRace_typed4 44) p al h
theorem air_xchgRace_storeUndef4 (p : Zig.Ptr) (al : Nat) : storeUndefEnc air_xchgRace 4 p al = Zig.storeUndef struct_atomic'Value!40!u32!41! al p :=
  Stored.storeUndefEnc (air_xchgRace_stored4 44) (encFor_dict rfl rfl rfl) p al
attribute [local air_sem ↓] air_xchgRace_store4 air_xchgRace_storeUndef4

theorem air_xchgRace_slots : slotsOf air_xchgRace = [(2, 4, 4), (5, 16, 8), (10, 16, 8)] := slotsOf_flat 2 (by decide +kernel)
theorem air_xchgRace_reg2 : regAlloc air_xchgRace 2 3 = false := regAlloc_flat 2 (by decide +kernel)
theorem air_xchgRace_copy2 : copyAlloc air_xchgRace 2 3 = false := copyAlloc_flat 2 (by decide +kernel)
theorem air_xchgRace_reg5 : regAlloc air_xchgRace 5 6 = false := regAlloc_flat 2 (by decide +kernel)
theorem air_xchgRace_copy5 : copyAlloc air_xchgRace 5 6 = false := copyAlloc_flat 2 (by decide +kernel)
theorem air_xchgRace_reg10 : regAlloc air_xchgRace 10 6 = false := regAlloc_flat 2 (by decide +kernel)
theorem air_xchgRace_copy10 : copyAlloc air_xchgRace 10 6 = false := copyAlloc_flat 2 (by decide +kernel)
attribute [local air_sem ↓] air_xchgRace_slots air_xchgRace_reg2 air_xchgRace_copy2 air_xchgRace_reg5 air_xchgRace_copy5 air_xchgRace_reg10 air_xchgRace_copy10
attribute [local air_sem] air_xchgRace_reg2 air_xchgRace_copy2 air_xchgRace_reg5 air_xchgRace_copy5 air_xchgRace_reg10 air_xchgRace_copy10

theorem plain_0 : _root_.Air2Lean.Sem.plain .std ["atomic.Value(threads.Phase).init", "atomic.Value(u32).init"] = true := by decide +kernel
theorem callee_0 : panicOf? "atomic.Value(threads.Phase).init" = none := (plain_at plain_0 0 rfl).1
theorem bound_0 : boundStdFn? "atomic.Value(threads.Phase).init" .std = none := (plain_at plain_0 0 rfl).2
theorem callee_1 : panicOf? "atomic.Value(u32).init" = none := (plain_at plain_0 1 rfl).1
theorem bound_1 : boundStdFn? "atomic.Value(u32).init" .std = none := (plain_at plain_0 1 rfl).2
theorem callee_2 : panicOf? "Thread.spawn__anon_2fe511292441" = none := rfl
theorem bound_2 : boundStdFn? "Thread.spawn__anon_2fe511292441" .std = some (.thread .spawn) := (rfl)
theorem callee_3 : panicOf? "Thread.join" = none := rfl
theorem bound_3 : boundStdFn? "Thread.join" .std = some (.thread .join) := (rfl)
theorem callee_4 : panicOf? "Thread.spawn__anon_38b097f79758" = none := rfl
theorem bound_4 : boundStdFn? "Thread.spawn__anon_38b097f79758" .std = some (.thread .spawn) := (rfl)
theorem callee_5 : panicOf? "Thread.spawn__anon_0e83ec0d980d" = none := rfl
theorem bound_5 : boundStdFn? "Thread.spawn__anon_0e83ec0d980d" .std = some (.thread .spawn) := (rfl)
theorem callee_6 : panicOf? "debug.FullPanic((function 'defaultPanic')).outOfBounds" = some .outOfBounds := rfl
theorem callee_7 : panicOf? "Thread.spawn__anon_5f7c1be7b058" = none := rfl
theorem bound_7 : boundStdFn? "Thread.spawn__anon_5f7c1be7b058" .std = some (.thread .spawn) := (rfl)

/-- The certified functions, by fully qualified name. -/
def table : Table := [
  "atomic.Value(threads.Phase).init",
  "atomic.Value(u32).init",
  "threads.writeFlag"]

def genArms : List (String × (List Value → Zig.MemM Value)) := [
  ("atomic.Value(threads.Phase).init", fun args =>
    StateT.lift ((fun v => (struct_atomic'Value!40!threads'Phase!41!.enc v)) <$> Threads.atomic_Value_threads_Phase_init (enum_threads'Phase.ofBits ((args.getD 0 .void).toBV 32)))),
  ("atomic.Value(u32).init", fun args =>
    StateT.lift ((fun v => (struct_atomic'Value!40!u32!41!.enc v)) <$> Threads.atomic_Value_u32_init ((args.getD 0 .void).toBV 32))),
  ("threads.writeFlag", fun args =>
    (fun _ => Value.void) <$> Threads.writeFlag ((args.getD 0 .void).toPtr))]

theorem gen_names : (genArms.map (·.1)).Nodup :=
  names_of (names := ["atomic.Value(threads.Phase).init", "atomic.Value(u32).init", "threads.writeFlag"]) rfl (by decide +kernel)

/-- The generated definitions as a call oracle (arguments decoded by type). -/
def gen : Oracle := answer (fun _ _ => StateT.lift stuck) genArms

@[local air_sem] theorem gen_at_0 (args : List Value) : gen "atomic.Value(threads.Phase).init" args =
    StateT.lift ((fun v => (struct_atomic'Value!40!threads'Phase!41!.enc v)) <$> Threads.atomic_Value_threads_Phase_init (enum_threads'Phase.ofBits ((args.getD 0 .void).toBV 32))) :=
  answer_at gen_names 0 rfl args
@[local air_sem] theorem gen_at_1 (args : List Value) : gen "atomic.Value(u32).init" args =
    StateT.lift ((fun v => (struct_atomic'Value!40!u32!41!.enc v)) <$> Threads.atomic_Value_u32_init ((args.getD 0 .void).toBV 32)) :=
  answer_at gen_names 1 rfl args
@[local air_sem] theorem gen_at_2 (args : List Value) : gen "threads.writeFlag" args =
    (fun _ => Value.void) <$> Threads.writeFlag ((args.getD 0 .void).toPtr) :=
  answer_at gen_names 2 rfl args

set_option maxHeartbeats 400000 in
/-- `atomic.Value(threads.Phase).init`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem atomic_Value_threads_Phase_init_step (call : Oracle) (p0 : enum_threads'Phase) (m : Zig.Mem) :
    (execFunc program call air_atomic_Value_threads_Phase_init [(Value.int false 32 (enum_threads'Phase.bits p0))]).run m =
      (fun v => ((struct_atomic'Value!40!threads'Phase!41!.enc v), m)) <$> Threads.atomic_Value_threads_Phase_init p0 := by
  conv => rhs; rw [Threads.atomic_Value_threads_Phase_init]
  simp (maxSteps := 2000000) only [air_sem, policy_atomic_Value_threads_Phase_init, entry_atomic_Value_threads_Phase_init, frame_atomic_Value_threads_Phase_init, source_0]

theorem atomic_Value_threads_Phase_init_fix (args : List Value)
    (h : argsOk air_atomic_Value_threads_Phase_init air_atomic_Value_threads_Phase_init.params.toList args = true) :
    execFunc program gen air_atomic_Value_threads_Phase_init args = gen "atomic.Value(threads.Phase).init" args := by
  replace h : argsOk air_atomic_Value_threads_Phase_init [0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : (valOk (.int false 32) v0 && valOk (.enum "threads.Phase" 6 true #[("idle", (0 : Int)), ("busy", (1 : Int)), ("done", (2 : Int))]) v0) = true := h0
  rw [enum_threads'Phase.inv h0]
  refine StateT.ext fun m => ?_
  rw [atomic_Value_threads_Phase_init_step gen (enum_threads'Phase.ofBits (v0.toBV 32))]
  simp only [air_sem]

set_option maxHeartbeats 400000 in
/-- `atomic.Value(u32).init`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem atomic_Value_u32_init_step (call : Oracle) (p0 : BitVec 32) (m : Zig.Mem) :
    (execFunc program call air_atomic_Value_u32_init [(Value.int false 32 p0)]).run m =
      (fun v => ((struct_atomic'Value!40!u32!41!.enc v), m)) <$> Threads.atomic_Value_u32_init p0 := by
  conv => rhs; rw [Threads.atomic_Value_u32_init]
  simp (maxSteps := 2000000) only [air_sem, policy_atomic_Value_u32_init, entry_atomic_Value_u32_init, frame_atomic_Value_u32_init, source_1]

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

set_option maxHeartbeats 600000 in
/-- `threads.writeFlag`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem writeFlag_step (call : Oracle) (p0 : Zig.Ptr) (m : Zig.Mem) :
    (execFunc program call air_writeFlag [(Value.ptr p0)]).run m =
      (fun r => (Value.void, r.2)) <$> (Threads.writeFlag p0).run m := by
  conv => rhs; rw [Threads.writeFlag]
  simp (maxSteps := 2000000) only [air_writeFlag, air_sem, policy_writeFlag, entry_writeFlag, frame_writeFlag, source_9]

theorem writeFlag_fix (args : List Value)
    (h : argsOk air_writeFlag air_writeFlag.params.toList args = true) :
    execFunc program gen air_writeFlag args = gen "threads.writeFlag" args := by
  replace h : argsOk air_writeFlag [0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOk (.ptr "one" false 8) v0 = true := h0
  rw [valOk_ptr (hs := by decide) h0]
  refine StateT.ext fun m => ?_
  rw [writeFlag_step gen v0.toPtr]
  simp only [air_sem]

/-- The generated program satisfies every certified function's AIR equation. -/
theorem gen_fixpoint : Fixpoint program gen table :=
  ⟨(by intro f args hp ha; rw [lookup_atomic_Value_threads_Phase_init] at hp; cases hp; exact atomic_Value_threads_Phase_init_fix args ha), (by intro f args hp ha; rw [lookup_atomic_Value_u32_init] at hp; cases hp; exact atomic_Value_u32_init_fix args ha), (by intro f args hp ha; rw [lookup_writeFlag] at hp; cases hp; exact writeFlag_fix args ha), trivial⟩

/-- The AIR semantics restricted to the certified names, using the complete original
program's lookup and cost policy, is below the
generated program: every terminating AIR behaviour is the generated definition's. -/
theorem run_le_gen : Lean.Order.PartialOrder.rel (runOn program table) gen :=
  run_le_of_table gen_fixpoint

/-- `atomic.Value(threads.Phase).init` makes no certified call: its AIR semantics equals the generated definition. -/
theorem atomic_Value_threads_Phase_init_run (p0 : enum_threads'Phase) (m : Zig.Mem) :
    (runOn program table "atomic.Value(threads.Phase).init" [(Value.int false 32 (enum_threads'Phase.bits p0))]).run m =
      (fun v => ((struct_atomic'Value!40!threads'Phase!41!.enc v), m)) <$> Threads.atomic_Value_threads_Phase_init p0 := by
  rw [runOn_of_lookup (by decide) lookup_atomic_Value_threads_Phase_init]
  exact atomic_Value_threads_Phase_init_step _ p0 m

theorem atomic_Value_threads_Phase_init_complete (p0 : enum_threads'Phase) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun v => ((struct_atomic'Value!40!threads'Phase!41!.enc v), m)) <$> Threads.atomic_Value_threads_Phase_init p0)
      ((runOn program table "atomic.Value(threads.Phase).init" [(Value.int false 32 (enum_threads'Phase.bits p0))]).run m) :=
  rel_of_eq (atomic_Value_threads_Phase_init_run p0 m).symm

/-- `atomic.Value(u32).init` makes no certified call: its AIR semantics equals the generated definition. -/
theorem atomic_Value_u32_init_run (p0 : BitVec 32) (m : Zig.Mem) :
    (runOn program table "atomic.Value(u32).init" [(Value.int false 32 p0)]).run m =
      (fun v => ((struct_atomic'Value!40!u32!41!.enc v), m)) <$> Threads.atomic_Value_u32_init p0 := by
  rw [runOn_of_lookup (by decide) lookup_atomic_Value_u32_init]
  exact atomic_Value_u32_init_step _ p0 m

theorem atomic_Value_u32_init_complete (p0 : BitVec 32) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun v => ((struct_atomic'Value!40!u32!41!.enc v), m)) <$> Threads.atomic_Value_u32_init p0)
      ((runOn program table "atomic.Value(u32).init" [(Value.int false 32 p0)]).run m) :=
  rel_of_eq (atomic_Value_u32_init_run p0 m).symm

/-- `threads.writeFlag` makes no certified call: its AIR semantics equals the generated definition. -/
theorem writeFlag_run (p0 : Zig.Ptr) (m : Zig.Mem) :
    (runOn program table "threads.writeFlag" [(Value.ptr p0)]).run m =
      (fun r => (Value.void, r.2)) <$> (Threads.writeFlag p0).run m := by
  rw [runOn_of_lookup (by decide) lookup_writeFlag]
  exact writeFlag_step _ p0 m

theorem writeFlag_complete (p0 : Zig.Ptr) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun r => (Value.void, r.2)) <$> (Threads.writeFlag p0).run m)
      ((runOn program table "threads.writeFlag" [(Value.ptr p0)]).run m) :=
  rel_of_eq (writeFlag_run p0 m).symm

/-- The spawn targets as functions of the program on their captured arguments, and the spawn policy.
A target without a task is no certified function: its child is stuck. -/
instance targets : SpawnTargets Threads.Tgt := .ofTask .available
  (fun
    | (.claim c0) => some ("threads.claim", [(Value.ptr c0)])
    | (.writeFlag c0) => some ("threads.writeFlag", [(Value.ptr c0)])
    | (.bump c0) => some ("threads.bump", [(Value.ptr c0)])
    | (.swapFlag c0) => some ("threads.swapFlag", [(Value.ptr c0)]))
  (fun
    | "threads.claim", args => some (.claim ((args.getD 0 .void).toPtr))
    | "threads.writeFlag", args => some (.writeFlag ((args.getD 0 .void).toPtr))
    | "threads.bump", args => some (.bump ((args.getD 0 .void).toPtr))
    | "threads.swapFlag", args => some (.swapFlag ((args.getD 0 .void).toPtr))
    | _, _ => none)

theorem spawn_policy : SpawnTargets.policy Threads.Tgt = .available := rfl

theorem target_claim (c0 : Zig.Ptr) :
    SpawnTargets.target? none "threads.claim" [(Value.ptr c0)] = some ((.claim c0) : Threads.Tgt) :=
  target_ofTask (by simp only [List.getD_cons_zero, List.getD_cons_succ, air_sem]) rfl rfl

theorem target_writeFlag (c0 : Zig.Ptr) :
    SpawnTargets.target? none "threads.writeFlag" [(Value.ptr c0)] = some ((.writeFlag c0) : Threads.Tgt) :=
  target_ofTask (by simp only [List.getD_cons_zero, List.getD_cons_succ, air_sem]) rfl rfl

theorem target_bump (c0 : Zig.Ptr) :
    SpawnTargets.target? none "threads.bump" [(Value.ptr c0)] = some ((.bump c0) : Threads.Tgt) :=
  target_ofTask (by simp only [List.getD_cons_zero, List.getD_cons_succ, air_sem]) rfl rfl

theorem target_swapFlag (c0 : Zig.Ptr) :
    SpawnTargets.target? none "threads.swapFlag" [(Value.ptr c0)] = some ((.swapFlag c0) : Threads.Tgt) :=
  target_ofTask (by simp only [List.getD_cons_zero, List.getD_cons_succ, air_sem]) rfl rfl

/-- The program has no open interface (`Sem.Environment`). -/
instance : Environment Threads.Tgt program := .empty (by decide +kernel)

/-- The certified concurrent functions, by fully qualified name. -/
def concTable : Table := [
  "threads.bump",
  "threads.claim",
  "threads.claimOnce",
  "threads.disjoint",
  "threads.parallelCounter",
  "threads.race",
  "threads.swapFlag",
  "threads.xchgRace"]

def genCArms : List (String × (List Value → Zig.ConcM Threads.Tgt Value)) := [
  ("threads.bump", fun args =>
    (fun _ => Value.void) <$> Threads.bump ((args.getD 0 .void).toPtr)),
  ("threads.claim", fun args =>
    (fun _ => Value.void) <$> Threads.claim ((args.getD 0 .void).toPtr)),
  ("threads.claimOnce", fun _ =>
    (fun v => (Value.ofExcept (fun x => (Value.int false 32 x)) v)) <$> Threads.claimOnce ),
  ("threads.disjoint", fun args =>
    (fun v => (Value.ofExcept (fun x => (Value.int false 32 x)) v)) <$> Threads.disjoint ((args.getD 0 .void).toBV 32) ((args.getD 1 .void).toBV 32)),
  ("threads.parallelCounter", fun args =>
    (fun v => (Value.ofExcept (fun x => (Value.int false 32 x)) v)) <$> Threads.parallelCounter ((args.getD 0 .void).toBV 32)),
  ("threads.race", fun args =>
    (fun v => (Value.ofExcept (fun x => (Value.int false 32 x)) v)) <$> Threads.race ((args.getD 0 .void).toBV 32) ((args.getD 1 .void).toBV 32)),
  ("threads.swapFlag", fun args =>
    (fun _ => Value.void) <$> Threads.swapFlag ((args.getD 0 .void).toPtr)),
  ("threads.xchgRace", fun args =>
    (fun v => (Value.ofExcept (fun x => (Value.int false 32 x)) v)) <$> Threads.xchgRace ((args.getD 0 .void).toBV 32) ((args.getD 1 .void).toBV 32)),
  ("atomic.Value(threads.Phase).init", fun args =>
    Zig.ConcM.liftMem (gen "atomic.Value(threads.Phase).init" args)),
  ("atomic.Value(u32).init", fun args =>
    Zig.ConcM.liftMem (gen "atomic.Value(u32).init" args)),
  ("threads.writeFlag", fun args =>
    Zig.ConcM.liftMem (gen "threads.writeFlag" args))]

theorem genC_names : (genCArms.map (·.1)).Nodup :=
  names_of (names := ["threads.bump", "threads.claim", "threads.claimOnce", "threads.disjoint", "threads.parallelCounter", "threads.race", "threads.swapFlag", "threads.xchgRace", "atomic.Value(threads.Phase).init", "atomic.Value(u32).init", "threads.writeFlag"]) rfl (by decide +kernel)

/-- The generated definitions as a call oracle of the concurrent functions; a function without a
sync op runs with no stop. -/
def genC : Oracle (Zig.ConcM Threads.Tgt) := answer (fun name args => Zig.ConcM.liftMem (gen name args)) genCArms

@[local air_sem] theorem genC_at_0 (args : List Value) : genC "threads.bump" args =
    (fun _ => Value.void) <$> Threads.bump ((args.getD 0 .void).toPtr) :=
  answer_at genC_names 0 rfl args
@[local air_sem] theorem genC_at_1 (args : List Value) : genC "threads.claim" args =
    (fun _ => Value.void) <$> Threads.claim ((args.getD 0 .void).toPtr) :=
  answer_at genC_names 1 rfl args
@[local air_sem] theorem genC_at_2 (args : List Value) : genC "threads.claimOnce" args =
    (fun v => (Value.ofExcept (fun x => (Value.int false 32 x)) v)) <$> Threads.claimOnce  :=
  answer_at genC_names 2 rfl args
@[local air_sem] theorem genC_at_3 (args : List Value) : genC "threads.disjoint" args =
    (fun v => (Value.ofExcept (fun x => (Value.int false 32 x)) v)) <$> Threads.disjoint ((args.getD 0 .void).toBV 32) ((args.getD 1 .void).toBV 32) :=
  answer_at genC_names 3 rfl args
@[local air_sem] theorem genC_at_4 (args : List Value) : genC "threads.parallelCounter" args =
    (fun v => (Value.ofExcept (fun x => (Value.int false 32 x)) v)) <$> Threads.parallelCounter ((args.getD 0 .void).toBV 32) :=
  answer_at genC_names 4 rfl args
@[local air_sem] theorem genC_at_5 (args : List Value) : genC "threads.race" args =
    (fun v => (Value.ofExcept (fun x => (Value.int false 32 x)) v)) <$> Threads.race ((args.getD 0 .void).toBV 32) ((args.getD 1 .void).toBV 32) :=
  answer_at genC_names 5 rfl args
@[local air_sem] theorem genC_at_6 (args : List Value) : genC "threads.swapFlag" args =
    (fun _ => Value.void) <$> Threads.swapFlag ((args.getD 0 .void).toPtr) :=
  answer_at genC_names 6 rfl args
@[local air_sem] theorem genC_at_7 (args : List Value) : genC "threads.xchgRace" args =
    (fun v => (Value.ofExcept (fun x => (Value.int false 32 x)) v)) <$> Threads.xchgRace ((args.getD 0 .void).toBV 32) ((args.getD 1 .void).toBV 32) :=
  answer_at genC_names 7 rfl args
@[local air_sem] theorem genC_at_8 (args : List Value) : genC "atomic.Value(threads.Phase).init" args =
    Zig.ConcM.liftMem (gen "atomic.Value(threads.Phase).init" args) :=
  answer_at genC_names 8 rfl args
@[local air_sem] theorem genC_at_9 (args : List Value) : genC "atomic.Value(u32).init" args =
    Zig.ConcM.liftMem (gen "atomic.Value(u32).init" args) :=
  answer_at genC_names 9 rfl args
@[local air_sem] theorem genC_at_10 (args : List Value) : genC "threads.writeFlag" args =
    Zig.ConcM.liftMem (gen "threads.writeFlag" args) :=
  answer_at genC_names 10 rfl args

/-- No answer of `gen` names a register cell. -/
theorem gen_cellFree : Renumber.Oracle.CellFree gen := by
  unfold gen
  refine Renumber.cellFree_of_answers ?_ ?_
  repeat' first | exact True.intro | refine And.intro ?_ ?_
  all_goals (intro name args h; dsimp only)
  all_goals repeat' first
    | exact Renumber.returns_enc_lift (by intro v; first | rfl | (cases v <;> rfl) | simp only [air_sem]) _
    | exact Renumber.returns_enc (by intro v; first | rfl | (cases v <;> rfl) | simp only [air_sem]) _
    | exact Renumber.modelCall_cellFree program _ _ h
    | exact Renumber.returns_stuck (M := Zig.MemM)
    | (refine Renumber.returns_lift_bind fun _ => ?_)
    | (refine LoopMonad.returns_bind (LoopMonad.returns_true _) fun _ _ => ?_)
    | split

/-- No answer of `genC` names a register cell. -/
theorem genC_cellFree : Renumber.Oracle.CellFree genC := by
  unfold genC
  refine Renumber.cellFree_of_answers ?_ ?_
  repeat' first | exact True.intro | refine And.intro ?_ ?_
  all_goals (intro name args h; dsimp only)
  all_goals repeat' first
    | exact Renumber.returns_enc_lift (by intro v; first | rfl | (cases v <;> rfl) | simp only [air_sem]) _
    | exact Renumber.returns_enc (by intro v; first | rfl | (cases v <;> rfl) | simp only [air_sem]) _
    | exact Renumber.modelCall_cellFree program _ _ h
    | exact Renumber.returns_stuck (M := Zig.MemM)
    | exact LoopMonad.returns_mem (gen_cellFree _ _ h)
    | exact Renumber.returns_shared (Renumber.modelCall_cellFree program _ _ h)
    | exact Renumber.returns_shared (gen_cellFree _ _ h)
    | exact Renumber.openCall_cellFree _ program _ _ h
    | (refine Renumber.returns_lift_bind fun _ => ?_)
    | (refine LoopMonad.returns_bind (LoopMonad.returns_true _) fun _ _ => ?_)
    | split

theorem air_bump_atomic0 : atomicFor? air_bump (.rmw .add) 5 = some (.int false 32 32) := rfl

/-- The generated exits of `threads.bump` as AIR exits. -/
def enc_bump : Threads.bumpExit → Exit
  | .ret => .ret .void
  | .br13 v => .br 13 (Value.int false 32 v)
  | .br5 => .br 5 .void
  | .br3 => .br 3 .void
  | .rep4 => .rep 4

set_option maxHeartbeats 2000000 in
theorem bump_loop4_body (call : Oracle (Zig.ConcM Threads.Tgt)) (args : List Value) (slots : List (InstId × Zig.Ptr)) (env : Env) (st : Frame) (x0 : Zig.Ptr)
    (s : Threads.bumpLocals) (h0 : env 0 = some (0, (Value.ptr x0))) (h1 : env 1 = some (4, (.cell 1 4 []))) :
    (execIteration ⟨program, air_bump, args, call, (fun _ => none), slots⟩ (Array.toList #[⟨5, 1, (.block #[⟨26, 1, (.line 3)⟩,
    ⟨6, 5, (.load (.inst 1))⟩,
    ⟨27, 1, (.line 3)⟩,
    ⟨7, 4, (.fieldPtr (.inst 0) 1)⟩,
    ⟨8, 5, (.load (.inst 7))⟩,
    ⟨9, 7, (.cmp .lt (.inst 6) (.inst 8))⟩,
    ⟨10, 6, (.condBr (.inst 9) #[⟨28, 1, (.line 4)⟩,
    ⟨11, 8, (.fieldPtr (.inst 0) 0)⟩,
    ⟨29, 1, (.line 4)⟩,
    ⟨12, 9, (.load (.inst 11))⟩,
    ⟨30, 1, (.line 4)⟩,
    ⟨13, 5, (.block #[⟨31, 1, (.dbg (some "self") (some (.inst 12)))⟩,
    ⟨32, 1, (.dbg (some "operand") (some (.int 5 (1 : Int))))⟩,
    ⟨33, 1, (.dbg (some "order") (some (.enumTag 10 (5 : Int))))⟩,
    ⟨34, 1, (.line 2)⟩,
    ⟨14, 4, (.fieldPtr (.inst 12) 0)⟩,
    ⟨15, 5, (.atomicRmw .add .seqCst (.inst 14) (.int 5 (1 : Int)))⟩,
    ⟨35, 1, (.line 2)⟩,
    ⟨16, 6, (.br 13 (.inst 15))⟩])⟩,
    ⟨36, 1, (.line 5)⟩,
    ⟨37, 1, (.dbg none none)⟩,
    ⟨38, 1, (.line 3)⟩,
    ⟨17, 5, (.load (.inst 1))⟩,
    ⟨39, 1, (.line 3)⟩,
    ⟨18, 5, (.arith .add .checked (.inst 17) (.int 5 (1 : Int)))⟩,
    ⟨19, 1, (.store (.inst 1) (.inst 18))⟩,
    ⟨20, 6, (.br 5 .void)⟩] #[⟨21, 6, (.br 3 .void)⟩])⟩])⟩,
    ⟨22, 6, (.repeat 4)⟩]) env).run (Frame.setCell st 1 (some (Value.int false 32 s.i))) =
      (fun r => (enc_bump r.1, (Frame.setCell st 1 (some (Value.int false 32 r.2.i))))) <$> (Threads.bump.loop4 x0).run s := by
  conv => rhs; rw [Threads.bump.loop4]
  simp (implicitDefEqProofs := false) (maxSteps := 2000000) only [air_bump_name, air_bump_dialect, air_bump_body, air_bump_types, air_bump_layouts, air_bump_params, air_bump_abiCalls, air_bump_ioModel, air_sem, enc_bump, policy_bump, entry_bump, frame_bump, air_bump_atomic0, source_2, Cert.after_loop, Cert.after_dispatch, mapRes, id_eq, h0, h1, Env.val, Frame.cell]
  all_goals repeat (first
    | with_reducible rfl
    | (refine bind_congr fun _ => ?_)
    | (refine ite_congr rfl (fun _ => ?_) fun _ => ?_)
    | rfl)

theorem bump_loop4_comm (call : Oracle (Zig.ConcM Threads.Tgt)) (args : List Value) (slots : List (InstId × Zig.Ptr)) (env : Env) (st : Frame) (x0 : Zig.Ptr)
    (s : Threads.bumpLocals) (h0 : env 0 = some (0, (Value.ptr x0))) (h1 : env 1 = some (4, (.cell 1 4 []))) :
    (execLoop ⟨program, air_bump, args, call, (fun _ => none), slots⟩ 4 #[⟨5, 1, (.block #[⟨26, 1, (.line 3)⟩,
    ⟨6, 5, (.load (.inst 1))⟩,
    ⟨27, 1, (.line 3)⟩,
    ⟨7, 4, (.fieldPtr (.inst 0) 1)⟩,
    ⟨8, 5, (.load (.inst 7))⟩,
    ⟨9, 7, (.cmp .lt (.inst 6) (.inst 8))⟩,
    ⟨10, 6, (.condBr (.inst 9) #[⟨28, 1, (.line 4)⟩,
    ⟨11, 8, (.fieldPtr (.inst 0) 0)⟩,
    ⟨29, 1, (.line 4)⟩,
    ⟨12, 9, (.load (.inst 11))⟩,
    ⟨30, 1, (.line 4)⟩,
    ⟨13, 5, (.block #[⟨31, 1, (.dbg (some "self") (some (.inst 12)))⟩,
    ⟨32, 1, (.dbg (some "operand") (some (.int 5 (1 : Int))))⟩,
    ⟨33, 1, (.dbg (some "order") (some (.enumTag 10 (5 : Int))))⟩,
    ⟨34, 1, (.line 2)⟩,
    ⟨14, 4, (.fieldPtr (.inst 12) 0)⟩,
    ⟨15, 5, (.atomicRmw .add .seqCst (.inst 14) (.int 5 (1 : Int)))⟩,
    ⟨35, 1, (.line 2)⟩,
    ⟨16, 6, (.br 13 (.inst 15))⟩])⟩,
    ⟨36, 1, (.line 5)⟩,
    ⟨37, 1, (.dbg none none)⟩,
    ⟨38, 1, (.line 3)⟩,
    ⟨17, 5, (.load (.inst 1))⟩,
    ⟨39, 1, (.line 3)⟩,
    ⟨18, 5, (.arith .add .checked (.inst 17) (.int 5 (1 : Int)))⟩,
    ⟨19, 1, (.store (.inst 1) (.inst 18))⟩,
    ⟨20, 6, (.br 5 .void)⟩] #[⟨21, 6, (.br 3 .void)⟩])⟩])⟩,
    ⟨22, 6, (.repeat 4)⟩] env).run (Frame.setCell st 1 (some (Value.int false 32 s.i))) =
      mapRes enc_bump (fun s : Threads.bumpLocals => (Frame.setCell st 1 (some (Value.int false 32 s.i)))) <$> (Zig.loop (Threads.bump.loop4 x0) Threads.bump.again4).run s := by
  unfold execLoop
  exact loop_comm _ _ (Exit.again 4) Threads.bump.again4 enc_bump (fun s : Threads.bumpLocals => (Frame.setCell st 1 (some (Value.int false 32 s.i))))
    (fun t => bump_loop4_body call args slots env st x0 t h0 h1)
    (by intro e; cases e <;> rfl) s

theorem bump_loop4_exits (x0 : Zig.Ptr) (s : Threads.bumpLocals) :
    Returns (fun r => Exit.again 4 (enc_bump r.1) = false ∧ exitOk [3] [] (enc_bump r.1) = true) ((Zig.loop (Threads.bump.loop4 x0) Threads.bump.again4).run s) := by
  let env : Env := (Env.set (Env.set (fun _ => none) 0 0 (Value.ptr x0)) 1 4 (.cell 1 4 []))
  exact returns_transfer (P := fun e => Exit.again 4 e = false ∧ exitOk [3] [] e = true) (F := fun s : Threads.bumpLocals => (Frame.setCell ({} : Frame) 1 (some (Value.int false 32 s.i))))
    (bump_loop4_comm (fun _ _ => Zig.ConcM.liftMem (StateT.lift stuck)) [] [] env {} x0 s (by simp [env, Env.set]) (by simp [env, Env.set]))
    (execLoop_ok _ 4 _ env [3] [] (by simp [wfBody, wfInst, wfCases]))

theorem bump_loop4 (call : Oracle (Zig.ConcM Threads.Tgt)) (args : List Value) (slots : List (InstId × Zig.Ptr)) (env : Env) (st : Frame) (B : Array Inst) (hB : B = #[⟨5, 1, (.block #[⟨26, 1, (.line 3)⟩,
    ⟨6, 5, (.load (.inst 1))⟩,
    ⟨27, 1, (.line 3)⟩,
    ⟨7, 4, (.fieldPtr (.inst 0) 1)⟩,
    ⟨8, 5, (.load (.inst 7))⟩,
    ⟨9, 7, (.cmp .lt (.inst 6) (.inst 8))⟩,
    ⟨10, 6, (.condBr (.inst 9) #[⟨28, 1, (.line 4)⟩,
    ⟨11, 8, (.fieldPtr (.inst 0) 0)⟩,
    ⟨29, 1, (.line 4)⟩,
    ⟨12, 9, (.load (.inst 11))⟩,
    ⟨30, 1, (.line 4)⟩,
    ⟨13, 5, (.block #[⟨31, 1, (.dbg (some "self") (some (.inst 12)))⟩,
    ⟨32, 1, (.dbg (some "operand") (some (.int 5 (1 : Int))))⟩,
    ⟨33, 1, (.dbg (some "order") (some (.enumTag 10 (5 : Int))))⟩,
    ⟨34, 1, (.line 2)⟩,
    ⟨14, 4, (.fieldPtr (.inst 12) 0)⟩,
    ⟨15, 5, (.atomicRmw .add .seqCst (.inst 14) (.int 5 (1 : Int)))⟩,
    ⟨35, 1, (.line 2)⟩,
    ⟨16, 6, (.br 13 (.inst 15))⟩])⟩,
    ⟨36, 1, (.line 5)⟩,
    ⟨37, 1, (.dbg none none)⟩,
    ⟨38, 1, (.line 3)⟩,
    ⟨17, 5, (.load (.inst 1))⟩,
    ⟨39, 1, (.line 3)⟩,
    ⟨18, 5, (.arith .add .checked (.inst 17) (.int 5 (1 : Int)))⟩,
    ⟨19, 1, (.store (.inst 1) (.inst 18))⟩,
    ⟨20, 6, (.br 5 .void)⟩] #[⟨21, 6, (.br 3 .void)⟩])⟩])⟩,
    ⟨22, 6, (.repeat 4)⟩])
    (x0 : Zig.Ptr) (s : Threads.bumpLocals)
    (h : env 0 = some (0, (Value.ptr x0)) ∧ env 1 = some (4, (.cell 1 4 [])) ∧ st.cells 1 = some (Value.int false 32 s.i)) :
    (execLoop ⟨program, air_bump, args, call, (fun _ => none), slots⟩ 4 B env).run st =
      mapRes enc_bump (fun s : Threads.bumpLocals => (Frame.setCell st 1 (some (Value.int false 32 s.i)))) <$>
        (Zig.loop (Threads.bump.loop4 x0) Threads.bump.again4).run s := by
  subst hB
  obtain ⟨h0, h1, hc1⟩ := h
  have e : (Frame.setCell st 1 (some (Value.int false 32 s.i))) = st := by rw [Frame.setCell_eq _ _ _ hc1]
  conv => lhs; rw [← e]
  exact bump_loop4_comm call args slots env st x0 s h0 h1

set_option maxHeartbeats 2400000 in
/-- `threads.bump`: the tree of the AIR semantics (under any call oracle) equals the generated definition's. -/
theorem bump_step (call : Oracle (Zig.ConcM Threads.Tgt)) (p0 : Zig.Ptr) :
    execFunc program call air_bump [(Value.ptr p0)] =
      (fun _ => Value.void) <$> Threads.bump p0 := by
  conv => rhs; rw [Threads.bump]
  simp (implicitDefEqProofs := false) (maxSteps := 2000000) only [air_bump_name, air_bump_dialect, air_bump_body, air_bump_types, air_bump_layouts, air_bump_params, air_bump_abiCalls, air_bump_ioModel, air_sem, enc_bump, policy_bump, entry_bump, frame_bump, air_bump_atomic0, source_2, Cert.after_loop, Cert.after_dispatch, mapRes, id_eq, Env.val, Frame.cell]
  all_goals repeat (first
    | with_reducible rfl
    | ((try with_reducible refine Cert.loop_alone ?_); (first | with_reducible refine Cert.loop_bind (bump_loop4 _ _ _ _ _ _ rfl _ _ ?_) (bump_loop4_exits _ _) (id_map _) ?_ | with_reducible refine Cert.loop_map (bump_loop4 _ _ _ _ _ _ rfl _ _ ?_) (bump_loop4_exits _ _) (id_map _) ?_ | with_reducible refine Cert.loop_self (bump_loop4 _ _ _ _ _ _ rfl _ _ ?_) (bump_loop4_exits _ _) (id_map _) ?_)
       focus (first | exact True.intro | (simp (config := { failIfUnchanged := false }) (implicitDefEqProofs := false) (maxSteps := 2000000) only [air_bump_name, air_bump_dialect, air_bump_body, air_bump_types, air_bump_layouts, air_bump_params, air_bump_abiCalls, air_bump_ioModel, air_sem, enc_bump, policy_bump, entry_bump, frame_bump, air_bump_atomic0, source_2, Cert.after_loop, Cert.after_dispatch, mapRes, id_eq, Env.val, Frame.cell, Exit.again, exitOk, and_self]; done))
       rintro ⟨e, s⟩ ⟨ha, hk⟩
       cases e <;> simp (config := { failIfUnchanged := false }) (implicitDefEqProofs := false) (maxSteps := 2000000) only [air_bump_name, air_bump_dialect, air_bump_body, air_bump_types, air_bump_layouts, air_bump_params, air_bump_abiCalls, air_bump_ioModel, air_sem, enc_bump, policy_bump, entry_bump, frame_bump, air_bump_atomic0, source_2, Cert.after_loop, Cert.after_dispatch, mapRes, id_eq, Env.val, Frame.cell, Exit.again, exitOk] at ha hk ⊢)
    | (refine bind_congr fun _ => ?_)
    | (refine ite_congr rfl (fun _ => ?_) fun _ => ?_)
    | rfl)

theorem bump_fix (args : List Value)
    (h : argsOk air_bump air_bump.params.toList args = true) :
    execFunc program genC air_bump args = genC "threads.bump" args := by
  replace h : argsOk air_bump [0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOk (.ptr "one" false 12) v0 = true := h0
  rw [valOk_ptr (hs := by decide) h0]
  rw [bump_step genC v0.toPtr]
  simp only [air_sem]

theorem air_claim_atomic0 : atomicFor? air_claim .cmpxchg 7 = some (.bits (enumPacked false 32 true #[("idle", 0), ("busy", 1), ("done", 2)]) 32 false) := rfl
theorem air_claim_atomic1 : atomicFor? air_claim (.rmw .add) 15 = some (.int false 32 32) := rfl
theorem air_claim_packedOk7 (w : Value) (hw : Encodes (fun e => Value.int false 32 (enum_threads'Phase.bits e)) (fun x => (enum_threads'Phase.ofBits (x.toBV 32))) w) : PackedDict.ok (enumPacked false 32 true #[("idle", 0), ("busy", 1), ("done", 2)]) w = true := Cert.packed_ok air_claim_packed7.via hw
theorem air_claim_loadBits7 {Tgt : Type} (r : Zig.AtomicOrder) (a : Nat) (p : Zig.Ptr) :
    (atomicLoadBits .little (some r) a p (enumPacked false 32 true #[("idle", 0), ("busy", 1), ("done", 2)]) : Zig.CM Tgt Frame Value) = (fun e => Value.int false 32 (enum_threads'Phase.bits e)) <$> Zig.atomicLoadAsC enum_threads'Phase r a p := Cert.atomicLoadBits_via air_claim_packed7.via .little r a p
theorem air_claim_loadBitsU7 {Tgt : Type} (a : Nat) (p : Zig.Ptr) :
    (atomicLoadBits .little none a p (enumPacked false 32 true #[("idle", 0), ("busy", 1), ("done", 2)]) : Zig.CM Tgt Frame Value) = (fun e => Value.int false 32 (enum_threads'Phase.bits e)) <$> Zig.atomicLoadUnorderedAsC enum_threads'Phase a p := Cert.atomicLoadBits_via_unordered air_claim_packed7.via .little a p
theorem air_claim_storeBits7 {Tgt : Type} (r : Zig.AtomicOrder) (a : Nat) (p : Zig.Ptr) (w : Value) (hw : Encodes (fun e => Value.int false 32 (enum_threads'Phase.bits e)) (fun x => (enum_threads'Phase.ofBits (x.toBV 32))) w) :
    (atomicStoreBits .little (some r) a p (enumPacked false 32 true #[("idle", 0), ("busy", 1), ("done", 2)]) w : Zig.CM Tgt Frame Unit) = Zig.atomicStoreAsC r a p ((fun x => (enum_threads'Phase.ofBits (x.toBV 32))) w) := (Cert.atomicStoreBits_at (Tgt := Tgt) air_claim_packed7.via .little r a p hw :)
theorem air_claim_storeBitsU7 {Tgt : Type} (a : Nat) (p : Zig.Ptr) (w : Value) (hw : Encodes (fun e => Value.int false 32 (enum_threads'Phase.bits e)) (fun x => (enum_threads'Phase.ofBits (x.toBV 32))) w) :
    (atomicStoreBits .little none a p (enumPacked false 32 true #[("idle", 0), ("busy", 1), ("done", 2)]) w : Zig.CM Tgt Frame Unit) = Zig.atomicStoreUnorderedAsC a p ((fun x => (enum_threads'Phase.ofBits (x.toBV 32))) w) := (Cert.atomicStoreBits_at_unordered (Tgt := Tgt) air_claim_packed7.via .little a p hw :)
theorem air_claim_rmwBits7 {Tgt : Type} (op : RmwOp) (r : Zig.AtomicOrder) (a : Nat) (p : Zig.Ptr) (w : Value) (hw : Encodes (fun e => Value.int false 32 (enum_threads'Phase.bits e)) (fun x => (enum_threads'Phase.ofBits (x.toBV 32))) w) :
    (atomicRmwBits .little op r a p (enumPacked false 32 true #[("idle", 0), ("busy", 1), ("done", 2)]) w : Zig.CM Tgt Frame Value) = (fun e => Value.int false 32 (enum_threads'Phase.bits e)) <$> Zig.atomicRmwAsC (rmwOf op) r a p ((fun x => (enum_threads'Phase.ofBits (x.toBV 32))) w) := (Cert.atomicRmwBits_at (Tgt := Tgt) air_claim_packed7.via .little r a p op hw :)
theorem air_claim_casBits7 {Tgt : Type} (s l : Zig.AtomicOrder) (a : Nat) (p : Zig.Ptr) (w : Value) (hw : Encodes (fun e => Value.int false 32 (enum_threads'Phase.bits e)) (fun x => (enum_threads'Phase.ofBits (x.toBV 32))) w) (v : Value) (hv : Encodes (fun e => Value.int false 32 (enum_threads'Phase.bits e)) (fun x => (enum_threads'Phase.ofBits (x.toBV 32))) v) :
    (cmpxchgBits .little false s l a p (enumPacked false 32 true #[("idle", 0), ("busy", 1), ("done", 2)]) w v : Zig.CM Tgt Frame Value) = Value.ofOpt (fun e => Value.int false 32 (enum_threads'Phase.bits e)) <$> Zig.cmpxchgAsC s l a p ((fun x => (enum_threads'Phase.ofBits (x.toBV 32))) w) ((fun x => (enum_threads'Phase.ofBits (x.toBV 32))) v) := (Cert.cmpxchgBits_at (Tgt := Tgt) air_claim_packed7.via .little s l a p false hw hv :)
theorem air_claim_casWeakBits7 {Tgt : Type} (s l : Zig.AtomicOrder) (a : Nat) (p : Zig.Ptr) (w : Value) (hw : Encodes (fun e => Value.int false 32 (enum_threads'Phase.bits e)) (fun x => (enum_threads'Phase.ofBits (x.toBV 32))) w) (v : Value) (hv : Encodes (fun e => Value.int false 32 (enum_threads'Phase.bits e)) (fun x => (enum_threads'Phase.ofBits (x.toBV 32))) v) :
    (cmpxchgBits .little true s l a p (enumPacked false 32 true #[("idle", 0), ("busy", 1), ("done", 2)]) w v : Zig.CM Tgt Frame Value) = Value.ofOpt (fun e => Value.int false 32 (enum_threads'Phase.bits e)) <$> Zig.cmpxchgWeakAsC s l a p ((fun x => (enum_threads'Phase.ofBits (x.toBV 32))) w) ((fun x => (enum_threads'Phase.ofBits (x.toBV 32))) v) := (Cert.cmpxchgBits_at (Tgt := Tgt) air_claim_packed7.via .little s l a p true hw hv :)
attribute [local air_sem ↓] air_claim_packedOk7 air_claim_loadBits7 air_claim_loadBitsU7 air_claim_storeBits7 air_claim_storeBitsU7 air_claim_rmwBits7 air_claim_casBits7 air_claim_casWeakBits7
theorem air_claim_name : air_claim.name = "threads.claim" := rfl
theorem air_claim_dialect : air_claim.dialect = { version := Air2Lean.ZigVersion.v0_16_0, arch := "aarch64", os := "macos", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["aes", "aggressive_fma", "alternate_sextload_cvt_f32_pattern", "altnzcv", "am", "arith_bcc_fusion", "arith_cbz_fusion", "ccdp", "ccidx", "ccpp", "complxnum", "contextidr_el2", "crc", "disable_latency_sched_heuristic", "dit", "dotprod", "el2vmsa", "el3", "flagm", "fp16fml", "fp_armv8", "fptoint", "fullfp16", "fuse_address", "fuse_aes", "fuse_arith_logic", "fuse_crypto_eor", "fuse_csel", "fuse_literals", "jsconv", "lor", "lse", "lse2", "mpam", "neon", "nv", "pan", "pan_rwv", "pauth", "perfmon", "predres", "ras", "rcpc", "rcpc_immo", "rdm", "sb", "sel2", "sha2", "sha3", "specrestrict", "ssbs", "store_pair_suppress", "tlb_rmi", "tracev8_4", "uaops", "v8_1a", "v8_2a", "v8_3a", "v8_4a", "v8a", "vh", "zcm_fpr64", "zcm_gpr64", "zcz", "zcz_gp"], linkLibc := (some true), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_claim_body : air_claim.body =
  #[⟨0, 0, (.arg 0)⟩,
    ⟨19, 1, (.line 2)⟩,
    ⟨1, 1, (.block #[⟨20, 1, (.line 2)⟩,
    ⟨2, 4, (.fieldPtr (.inst 0) 0)⟩,
    ⟨21, 1, (.line 2)⟩,
    ⟨3, 5, (.load (.inst 2))⟩,
    ⟨22, 1, (.line 2)⟩,
    ⟨4, 6, (.block #[⟨23, 1, (.dbg (some "self") (some (.inst 3)))⟩,
    ⟨24, 1, (.dbg (some "expected_value") (some (.enumTag 7 (0 : Int))))⟩,
    ⟨25, 1, (.dbg (some "new_value") (some (.enumTag 7 (1 : Int))))⟩,
    ⟨26, 1, (.dbg (some "success_order") (some (.enumTag 8 (4 : Int))))⟩,
    ⟨27, 1, (.dbg (some "fail_order") (some (.enumTag 8 (2 : Int))))⟩,
    ⟨28, 1, (.line 8)⟩,
    ⟨5, 10, (.fieldPtr (.inst 3) 0)⟩,
    ⟨6, 6, (.cmpxchg false (.inst 5) (.enumTag 7 (0 : Int)) (.enumTag 7 (1 : Int)) .acqRel .acquire)⟩,
    ⟨29, 1, (.line 8)⟩,
    ⟨7, 11, (.br 4 (.inst 6))⟩])⟩,
    ⟨8, 12, (.isNull (.inst 4))⟩,
    ⟨9, 11, (.condBr (.inst 8) #[⟨30, 1, (.line 3)⟩,
    ⟨10, 13, (.fieldPtr (.inst 0) 1)⟩,
    ⟨31, 1, (.line 3)⟩,
    ⟨11, 14, (.load (.inst 10))⟩,
    ⟨32, 1, (.line 3)⟩,
    ⟨12, 15, (.block #[⟨33, 1, (.dbg (some "self") (some (.inst 11)))⟩,
    ⟨34, 1, (.dbg (some "operand") (some (.int 15 (1 : Int))))⟩,
    ⟨35, 1, (.dbg (some "order") (some (.enumTag 8 (1 : Int))))⟩,
    ⟨36, 1, (.line 2)⟩,
    ⟨13, 17, (.fieldPtr (.inst 11) 0)⟩,
    ⟨14, 15, (.atomicRmw .add .monotonic (.inst 13) (.int 15 (1 : Int)))⟩,
    ⟨37, 1, (.line 2)⟩,
    ⟨15, 11, (.br 12 (.inst 14))⟩])⟩,
    ⟨16, 11, (.br 1 .void)⟩] #[⟨17, 11, (.br 1 .void)⟩])⟩])⟩,
    ⟨18, 11, (.ret .void)⟩] := rfl
theorem air_claim_types : air_claim.types = #[(.ptr "one" false 18), .void, (.ptr "one" false 0), (.ptr "one" true 0), (.ptr "one" false 5), (.ptr "one" false 19), (.optional 7), (.enum "threads.Phase" 15 true #[("idle", (0 : Int)), ("busy", (1 : Int)), ("done", (2 : Int))]), (.enum "builtin.AtomicOrder" 20 true #[("unordered", (0 : Int)), ("monotonic", (1 : Int)), ("acquire", (2 : Int)), ("release", (3 : Int)), ("acq_rel", (4 : Int)), ("seq_cst", (5 : Int))]), (.ptr "one" true 5), (.ptr "one" false 7), .noreturn, .bool, (.ptr "one" false 14), (.ptr "one" false 21), (.int false 32), (.ptr "one" true 14), (.ptr "one" false 15), (.struct "threads.ClaimCtx" "auto" #[("phase", 5), ("wins", 14)]), (.struct "atomic.Value(threads.Phase)" "extern" #[("raw", 7)]), (.int false 3), (.struct "atomic.Value(u32)" "extern" #[("raw", 15)])] := rfl
theorem air_claim_layouts : air_claim.layouts = #[{ size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 16), align := (some 8), offsets := #[0, 8], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_claim_params : air_claim.params = #[0] := rfl
theorem air_claim_abiCalls : air_claim.abiCalls = #[] := (rfl)
theorem air_claim_ioModel : air_claim.ioModel = .std := rfl

set_option maxHeartbeats 2200000 in
/-- `threads.claim`: the tree of the AIR semantics (under any call oracle) equals the generated definition's. -/
theorem claim_step (call : Oracle (Zig.ConcM Threads.Tgt)) (p0 : Zig.Ptr) :
    execFunc program call air_claim [(Value.ptr p0)] =
      (fun _ => Value.void) <$> Threads.claim p0 := by
  conv => rhs; rw [Threads.claim]
  simp (implicitDefEqProofs := false) (maxSteps := 2000000) only [air_claim_name, air_claim_dialect, air_claim_body, air_claim_types, air_claim_layouts, air_claim_params, air_claim_abiCalls, air_claim_ioModel, air_sem, policy_claim, entry_claim, frame_claim, air_claim_atomic0, air_claim_atomic1, source_3]

theorem claim_fix (args : List Value)
    (h : argsOk air_claim air_claim.params.toList args = true) :
    execFunc program genC air_claim args = genC "threads.claim" args := by
  replace h : argsOk air_claim [0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOk (.ptr "one" false 18) v0 = true := h0
  rw [valOk_ptr (hs := by decide) h0]
  rw [claim_step genC v0.toPtr]
  simp only [air_sem]

theorem air_claimOnce_atomic0 : atomicFor? air_claimOnce .load 9 = some (.int false 32 32) := rfl
theorem air_claimOnce_atomic1 : atomicFor? air_claimOnce .load 5 = some (.bits (enumPacked false 32 true #[("idle", 0), ("busy", 1), ("done", 2)]) 32 false) := rfl
theorem air_claimOnce_packedOk5 (w : Value) (hw : Encodes (fun e => Value.int false 32 (enum_threads'Phase.bits e)) (fun x => (enum_threads'Phase.ofBits (x.toBV 32))) w) : PackedDict.ok (enumPacked false 32 true #[("idle", 0), ("busy", 1), ("done", 2)]) w = true := Cert.packed_ok air_claimOnce_packed5.via hw
theorem air_claimOnce_loadBits5 {Tgt : Type} (r : Zig.AtomicOrder) (a : Nat) (p : Zig.Ptr) :
    (atomicLoadBits .little (some r) a p (enumPacked false 32 true #[("idle", 0), ("busy", 1), ("done", 2)]) : Zig.CM Tgt Frame Value) = (fun e => Value.int false 32 (enum_threads'Phase.bits e)) <$> Zig.atomicLoadAsC enum_threads'Phase r a p := Cert.atomicLoadBits_via air_claimOnce_packed5.via .little r a p
theorem air_claimOnce_loadBitsU5 {Tgt : Type} (a : Nat) (p : Zig.Ptr) :
    (atomicLoadBits .little none a p (enumPacked false 32 true #[("idle", 0), ("busy", 1), ("done", 2)]) : Zig.CM Tgt Frame Value) = (fun e => Value.int false 32 (enum_threads'Phase.bits e)) <$> Zig.atomicLoadUnorderedAsC enum_threads'Phase a p := Cert.atomicLoadBits_via_unordered air_claimOnce_packed5.via .little a p
theorem air_claimOnce_storeBits5 {Tgt : Type} (r : Zig.AtomicOrder) (a : Nat) (p : Zig.Ptr) (w : Value) (hw : Encodes (fun e => Value.int false 32 (enum_threads'Phase.bits e)) (fun x => (enum_threads'Phase.ofBits (x.toBV 32))) w) :
    (atomicStoreBits .little (some r) a p (enumPacked false 32 true #[("idle", 0), ("busy", 1), ("done", 2)]) w : Zig.CM Tgt Frame Unit) = Zig.atomicStoreAsC r a p ((fun x => (enum_threads'Phase.ofBits (x.toBV 32))) w) := (Cert.atomicStoreBits_at (Tgt := Tgt) air_claimOnce_packed5.via .little r a p hw :)
theorem air_claimOnce_storeBitsU5 {Tgt : Type} (a : Nat) (p : Zig.Ptr) (w : Value) (hw : Encodes (fun e => Value.int false 32 (enum_threads'Phase.bits e)) (fun x => (enum_threads'Phase.ofBits (x.toBV 32))) w) :
    (atomicStoreBits .little none a p (enumPacked false 32 true #[("idle", 0), ("busy", 1), ("done", 2)]) w : Zig.CM Tgt Frame Unit) = Zig.atomicStoreUnorderedAsC a p ((fun x => (enum_threads'Phase.ofBits (x.toBV 32))) w) := (Cert.atomicStoreBits_at_unordered (Tgt := Tgt) air_claimOnce_packed5.via .little a p hw :)
theorem air_claimOnce_rmwBits5 {Tgt : Type} (op : RmwOp) (r : Zig.AtomicOrder) (a : Nat) (p : Zig.Ptr) (w : Value) (hw : Encodes (fun e => Value.int false 32 (enum_threads'Phase.bits e)) (fun x => (enum_threads'Phase.ofBits (x.toBV 32))) w) :
    (atomicRmwBits .little op r a p (enumPacked false 32 true #[("idle", 0), ("busy", 1), ("done", 2)]) w : Zig.CM Tgt Frame Value) = (fun e => Value.int false 32 (enum_threads'Phase.bits e)) <$> Zig.atomicRmwAsC (rmwOf op) r a p ((fun x => (enum_threads'Phase.ofBits (x.toBV 32))) w) := (Cert.atomicRmwBits_at (Tgt := Tgt) air_claimOnce_packed5.via .little r a p op hw :)
theorem air_claimOnce_casBits5 {Tgt : Type} (s l : Zig.AtomicOrder) (a : Nat) (p : Zig.Ptr) (w : Value) (hw : Encodes (fun e => Value.int false 32 (enum_threads'Phase.bits e)) (fun x => (enum_threads'Phase.ofBits (x.toBV 32))) w) (v : Value) (hv : Encodes (fun e => Value.int false 32 (enum_threads'Phase.bits e)) (fun x => (enum_threads'Phase.ofBits (x.toBV 32))) v) :
    (cmpxchgBits .little false s l a p (enumPacked false 32 true #[("idle", 0), ("busy", 1), ("done", 2)]) w v : Zig.CM Tgt Frame Value) = Value.ofOpt (fun e => Value.int false 32 (enum_threads'Phase.bits e)) <$> Zig.cmpxchgAsC s l a p ((fun x => (enum_threads'Phase.ofBits (x.toBV 32))) w) ((fun x => (enum_threads'Phase.ofBits (x.toBV 32))) v) := (Cert.cmpxchgBits_at (Tgt := Tgt) air_claimOnce_packed5.via .little s l a p false hw hv :)
theorem air_claimOnce_casWeakBits5 {Tgt : Type} (s l : Zig.AtomicOrder) (a : Nat) (p : Zig.Ptr) (w : Value) (hw : Encodes (fun e => Value.int false 32 (enum_threads'Phase.bits e)) (fun x => (enum_threads'Phase.ofBits (x.toBV 32))) w) (v : Value) (hv : Encodes (fun e => Value.int false 32 (enum_threads'Phase.bits e)) (fun x => (enum_threads'Phase.ofBits (x.toBV 32))) v) :
    (cmpxchgBits .little true s l a p (enumPacked false 32 true #[("idle", 0), ("busy", 1), ("done", 2)]) w v : Zig.CM Tgt Frame Value) = Value.ofOpt (fun e => Value.int false 32 (enum_threads'Phase.bits e)) <$> Zig.cmpxchgWeakAsC s l a p ((fun x => (enum_threads'Phase.ofBits (x.toBV 32))) w) ((fun x => (enum_threads'Phase.ofBits (x.toBV 32))) v) := (Cert.cmpxchgBits_at (Tgt := Tgt) air_claimOnce_packed5.via .little s l a p true hw hv :)
attribute [local air_sem ↓] air_claimOnce_packedOk5 air_claimOnce_loadBits5 air_claimOnce_loadBitsU5 air_claimOnce_storeBits5 air_claimOnce_storeBitsU5 air_claimOnce_rmwBits5 air_claimOnce_casBits5 air_claimOnce_casWeakBits5
theorem air_claimOnce_init2 : (initCount? air_claimOnce 13 == some (Array.size (α := _root_.Air2Lean.Val) #[(.inst 6)])) = true := rfl
theorem air_claimOnce_sentinel13 : sentinelValue? air_claimOnce 13 = none := rfl

set_option maxHeartbeats 4600000 in
set_option maxRecDepth 1760 in
/-- `threads.claimOnce`: the tree of the AIR semantics, with the generated program answering its calls, equals the generated definition's. -/
theorem claimOnce_step  :
    execFunc program genC air_claimOnce [] =
      (fun v => (Value.ofExcept (fun x => (Value.int false 32 x)) v)) <$> Threads.claimOnce  := by
  conv => rhs; rw [Threads.claimOnce]
  simp (implicitDefEqProofs := false) (maxSteps := 2000000) only [air_claimOnce_name, air_claimOnce_dialect, air_claimOnce_body, air_claimOnce_types, air_claimOnce_layouts, air_claimOnce_params, air_claimOnce_abiCalls, air_claimOnce_ioModel, air_sem, policy_claimOnce, entry_claimOnce, frame_claimOnce, air_claimOnce_atomic0, air_claimOnce_atomic1, air_claimOnce_init2, air_claimOnce_sentinel13, spawn_policy, Option.toList_none, Value.items?_ofList, target_claim, source_4, callee_0, bound_0, callee_1, bound_1, callee_2, bound_2, callee_3, bound_3]
  all_goals repeat (first
    | with_reducible rfl
    | (refine bind_congr (Prod.forall.2 fun _ _ => ?_); try dsimp only)
    | (refine bind_congr fun _ => ?_)
    | (refine ite_congr rfl (fun _ => ?_) fun _ => ?_)
    | (split <;> simp (config := { failIfUnchanged := false }) (implicitDefEqProofs := false) (maxSteps := 2000000) only [air_claimOnce_name, air_claimOnce_dialect, air_claimOnce_body, air_claimOnce_types, air_claimOnce_layouts, air_claimOnce_params, air_claimOnce_abiCalls, air_claimOnce_ioModel, air_sem, policy_claimOnce, entry_claimOnce, frame_claimOnce, air_claimOnce_atomic0, air_claimOnce_atomic1, air_claimOnce_init2, air_claimOnce_sentinel13, spawn_policy, Option.toList_none, Value.items?_ofList, target_claim, source_4, callee_0, bound_0, callee_1, bound_1, callee_2, bound_2, callee_3, bound_3])
    | rfl)

theorem claimOnce_fix (args : List Value)
    (h : argsOk air_claimOnce air_claimOnce.params.toList args = true) :
    execFunc program genC air_claimOnce args = genC "threads.claimOnce" args := by
  replace h : argsOk air_claimOnce [] args = true := h
  obtain rfl := argsOk_nil h
  rw [claimOnce_step ]
  simp only [air_sem]

theorem air_disjoint_init0 : (initCount? air_disjoint 6 == some (Array.size (α := _root_.Air2Lean.Val) #[(.inst 6)])) = true := rfl
theorem air_disjoint_init1 : (initCount? air_disjoint 6 == some (Array.size (α := _root_.Air2Lean.Val) #[(.inst 11)])) = true := rfl
theorem air_disjoint_sentinel6 : sentinelValue? air_disjoint 6 = none := rfl

set_option maxHeartbeats 4000000 in
/-- `threads.disjoint`: the tree of the AIR semantics (under any call oracle) equals the generated definition's. -/
theorem disjoint_step (call : Oracle (Zig.ConcM Threads.Tgt)) (p0 : BitVec 32) (p1 : BitVec 32) :
    execFunc program call air_disjoint [(Value.int false 32 p0), (Value.int false 32 p1)] =
      (fun v => (Value.ofExcept (fun x => (Value.int false 32 x)) v)) <$> Threads.disjoint p0 p1 := by
  conv => rhs; rw [Threads.disjoint]
  simp (implicitDefEqProofs := false) (maxSteps := 2000000) only [air_disjoint_name, air_disjoint_dialect, air_disjoint_body, air_disjoint_types, air_disjoint_layouts, air_disjoint_params, air_disjoint_abiCalls, air_disjoint_ioModel, air_sem, policy_disjoint, entry_disjoint, frame_disjoint, air_disjoint_init0, air_disjoint_init1, air_disjoint_sentinel6, spawn_policy, Option.toList_none, Value.items?_ofList, target_writeFlag, source_5, callee_3, bound_3, callee_4, bound_4]
  all_goals repeat (first
    | with_reducible rfl
    | (refine bind_congr (Prod.forall.2 fun _ _ => ?_); try dsimp only)
    | (refine bind_congr fun _ => ?_)
    | (refine ite_congr rfl (fun _ => ?_) fun _ => ?_)
    | (split <;> simp (config := { failIfUnchanged := false }) (implicitDefEqProofs := false) (maxSteps := 2000000) only [air_disjoint_name, air_disjoint_dialect, air_disjoint_body, air_disjoint_types, air_disjoint_layouts, air_disjoint_params, air_disjoint_abiCalls, air_disjoint_ioModel, air_sem, policy_disjoint, entry_disjoint, frame_disjoint, air_disjoint_init0, air_disjoint_init1, air_disjoint_sentinel6, spawn_policy, Option.toList_none, Value.items?_ofList, target_writeFlag, source_5, callee_3, bound_3, callee_4, bound_4])
    | rfl)

theorem disjoint_fix (args : List Value)
    (h : argsOk air_disjoint air_disjoint.params.toList args = true) :
    execFunc program genC air_disjoint args = genC "threads.disjoint" args := by
  replace h : argsOk air_disjoint [0, 0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain ⟨v1, args, rfl, h1, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOk (.int false 32) v0 = true := h0
  rw [valOk_int h0]
  replace h1 : valOk (.int false 32) v1 = true := h1
  rw [valOk_int h1]
  rw [disjoint_step genC (v0.toBV 32) (v1.toBV 32)]
  simp only [air_sem]

theorem air_parallelCounter_atomic0 : atomicFor? air_parallelCounter .load 0 = some (.int false 32 32) := rfl
theorem air_parallelCounter_init1 : (initCount? air_parallelCounter 19 == some (Array.size (α := _root_.Air2Lean.Val) #[(.inst 39)])) = true := rfl
theorem air_parallelCounter_sentinel19 : sentinelValue? air_parallelCounter 19 = none := rfl

/-- The generated exits of `threads.parallelCounter` as AIR exits. -/
def enc_parallelCounter : Threads.parallelCounterExit → Exit
  | .ret v => .ret (Value.ofExcept (fun x => (Value.int false 32 x)) v)
  | .br11 => .br 11 .void
  | .br8 => .br 8 .void
  | .br51 => .br 51 .void
  | .br61 => .br 61 .void
  | .br58 => .br 58 .void
  | .br34 => .br 34 .void
  | .br31 => .br 31 .void
  | .br90 => .br 90 .void
  | .br87 => .br 87 .void
  | .br102 v => .br 102 (Value.int false 32 v)
  | .rep9 => .rep 9
  | .rep59 => .rep 59
  | .rep32 => .rep 32
  | .rep88 => .rep 88

set_option maxHeartbeats 1800000 in
theorem parallelCounter_loop88_body (args : List Value) (slots : List (InstId × Zig.Ptr)) (env : Env) (st : Frame) (x25 : Zig.Ptr)
    (s : Threads.parallelCounterLocals) (h25 : env 25 = some (16, (Value.ptr x25))) (h85 : env 85 = some (8, (.cell 85 8 []))) :
    (execIteration ⟨program, air_parallelCounter, args, genC, (fun _ => none), slots⟩ (Array.toList #[⟨89, 9, (.load (.inst 85))⟩,
    ⟨90, 2, (.block #[⟨91, 11, (.bitcast false (.inst 89))⟩,
    ⟨92, 12, (.cmp .lt (.inst 91) (.int 11 (4 : Int)))⟩,
    ⟨93, 10, (.condBr (.inst 92) #[⟨141, 2, (.line 12)⟩,
    ⟨94, 24, (.ptrElemVal (.inst 25) (.inst 89))⟩,
    ⟨142, 2, (.line 12)⟩,
    ⟨95, 2, (.call (.func "Thread.join" false none) #[(.inst 94)])⟩,
    ⟨143, 2, (.line 12)⟩,
    ⟨144, 2, (.dbg none none)⟩,
    ⟨96, 10, (.br 90 .void)⟩] #[⟨97, 10, (.br 87 .void)⟩])⟩])⟩,
    ⟨98, 9, (.arith .add .unchecked (.inst 89) (.int 9 (1 : Int)))⟩,
    ⟨99, 2, (.store (.inst 85) (.inst 98))⟩,
    ⟨100, 10, (.repeat 88)⟩]) env).run (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell st 6 (some (Value.int false 64 s.local6))) 27 (some (Value.int false 64 s.started))) 29 (some (Value.int false 64 s.local29))) 44 (some (Value.int false 64 s.local44))) 85 (some (Value.int false 64 s.local85))) =
      (fun r => (enc_parallelCounter r.1, (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell st 6 (some (Value.int false 64 r.2.local6))) 27 (some (Value.int false 64 r.2.started))) 29 (some (Value.int false 64 r.2.local29))) 44 (some (Value.int false 64 r.2.local44))) 85 (some (Value.int false 64 r.2.local85))))) <$> (Threads.parallelCounter.loop88 x25).run s := by
  conv => rhs; rw [Threads.parallelCounter.loop88]
  simp (implicitDefEqProofs := false) (maxSteps := 2000000) only [air_parallelCounter_name, air_parallelCounter_dialect, air_parallelCounter_body, air_parallelCounter_types, air_parallelCounter_layouts, air_parallelCounter_params, air_parallelCounter_abiCalls, air_parallelCounter_ioModel, air_sem, enc_parallelCounter, policy_parallelCounter, entry_parallelCounter, frame_parallelCounter, Renumber.execFuncAt, Renumber.execFuncVAt, Renumber.selFrame, air_parallelCounter_atomic0, air_parallelCounter_init1, air_parallelCounter_sentinel19, spawn_policy, Option.toList_none, Value.items?_ofList, target_bump, source_6, callee_1, bound_1, callee_3, bound_3, callee_5, bound_5, callee_6, Cert.after_loop, Cert.after_dispatch, mapRes, id_eq, h25, h85, Env.val, Frame.cell]
  all_goals repeat (first
    | with_reducible rfl
    | (rw [checkSliceEnd_of ?bound]; (case bound => simp (config := { failIfUnchanged := false }) only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega); simp only [Zig.CNorm.liftMem_pure, pure_bind])
    | (rw [checkCopyLen_of ?bound]; (case bound => simp (config := { failIfUnchanged := false }) only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega); simp only [Zig.CNorm.liftMem_pure, pure_bind])
    | (with_reducible refine memcpy_countC_map ?count ..; (case count => simp (config := { failIfUnchanged := false }) only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega))
    | (with_reducible refine (memcpy_countC (by omega) ..).trans ?_)
    | (with_reducible refine bind_congr_pureC fun _ h => ?_; first | (with_reducible replace h := add_ok h; simp (config := { failIfUnchanged := false }) only [le_toNat, lt_toNat, eq_toNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h) | (with_reducible replace h := sub_ok h; simp (config := { failIfUnchanged := false }) only [le_toNat, lt_toNat, eq_toNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h))
    | (with_reducible refine ite_congr rfl (fun h => ?_) fun h => ?_ <;> simp (config := { failIfUnchanged := false }) only [le_toNat, lt_toNat, eq_toNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h)
    | (refine bind_congr (Prod.forall.2 fun _ _ => ?_); try dsimp only)
    | (with_reducible refine bind_congr fun _ => ?_)
    | (with_reducible refine ite_congr rfl (fun _ => ?_) fun _ => ?_)
    | (split <;> simp (config := { failIfUnchanged := false }) (implicitDefEqProofs := false) (maxSteps := 2000000) only [air_parallelCounter_name, air_parallelCounter_dialect, air_parallelCounter_body, air_parallelCounter_types, air_parallelCounter_layouts, air_parallelCounter_params, air_parallelCounter_abiCalls, air_parallelCounter_ioModel, air_sem, enc_parallelCounter, policy_parallelCounter, entry_parallelCounter, frame_parallelCounter, Renumber.execFuncAt, Renumber.execFuncVAt, Renumber.selFrame, air_parallelCounter_atomic0, air_parallelCounter_init1, air_parallelCounter_sentinel19, spawn_policy, Option.toList_none, Value.items?_ofList, target_bump, source_6, callee_1, bound_1, callee_3, bound_3, callee_5, bound_5, callee_6, Cert.after_loop, Cert.after_dispatch, mapRes, id_eq, h25, h85, Env.val, Frame.cell, Exit.again, exitOk])
    | rfl)

theorem parallelCounter_loop88_comm (args : List Value) (slots : List (InstId × Zig.Ptr)) (env : Env) (st : Frame) (x25 : Zig.Ptr)
    (s : Threads.parallelCounterLocals) (h25 : env 25 = some (16, (Value.ptr x25))) (h85 : env 85 = some (8, (.cell 85 8 []))) :
    (execLoop ⟨program, air_parallelCounter, args, genC, (fun _ => none), slots⟩ 88 #[⟨89, 9, (.load (.inst 85))⟩,
    ⟨90, 2, (.block #[⟨91, 11, (.bitcast false (.inst 89))⟩,
    ⟨92, 12, (.cmp .lt (.inst 91) (.int 11 (4 : Int)))⟩,
    ⟨93, 10, (.condBr (.inst 92) #[⟨141, 2, (.line 12)⟩,
    ⟨94, 24, (.ptrElemVal (.inst 25) (.inst 89))⟩,
    ⟨142, 2, (.line 12)⟩,
    ⟨95, 2, (.call (.func "Thread.join" false none) #[(.inst 94)])⟩,
    ⟨143, 2, (.line 12)⟩,
    ⟨144, 2, (.dbg none none)⟩,
    ⟨96, 10, (.br 90 .void)⟩] #[⟨97, 10, (.br 87 .void)⟩])⟩])⟩,
    ⟨98, 9, (.arith .add .unchecked (.inst 89) (.int 9 (1 : Int)))⟩,
    ⟨99, 2, (.store (.inst 85) (.inst 98))⟩,
    ⟨100, 10, (.repeat 88)⟩] env).run (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell st 6 (some (Value.int false 64 s.local6))) 27 (some (Value.int false 64 s.started))) 29 (some (Value.int false 64 s.local29))) 44 (some (Value.int false 64 s.local44))) 85 (some (Value.int false 64 s.local85))) =
      mapRes enc_parallelCounter (fun s : Threads.parallelCounterLocals => (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell st 6 (some (Value.int false 64 s.local6))) 27 (some (Value.int false 64 s.started))) 29 (some (Value.int false 64 s.local29))) 44 (some (Value.int false 64 s.local44))) 85 (some (Value.int false 64 s.local85)))) <$> (Zig.loop (Threads.parallelCounter.loop88 x25) Threads.parallelCounter.again88).run s := by
  unfold execLoop
  exact loop_comm _ _ (Exit.again 88) Threads.parallelCounter.again88 enc_parallelCounter (fun s : Threads.parallelCounterLocals => (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell st 6 (some (Value.int false 64 s.local6))) 27 (some (Value.int false 64 s.started))) 29 (some (Value.int false 64 s.local29))) 44 (some (Value.int false 64 s.local44))) 85 (some (Value.int false 64 s.local85))))
    (fun t => parallelCounter_loop88_body args slots env st x25 t h25 h85)
    (by intro e; cases e <;> rfl) s

theorem parallelCounter_loop88_exits (x25 : Zig.Ptr) (s : Threads.parallelCounterLocals) :
    Returns (fun r => Exit.again 88 (enc_parallelCounter r.1) = false ∧ exitOk [87] [] (enc_parallelCounter r.1) = true) ((Zig.loop (Threads.parallelCounter.loop88 x25) Threads.parallelCounter.again88).run s) := by
  let env : Env := (Env.set (Env.set (fun _ => none) 25 16 (Value.ptr x25)) 85 8 (.cell 85 8 []))
  exact returns_transfer (P := fun e => Exit.again 88 e = false ∧ exitOk [87] [] e = true) (F := fun s : Threads.parallelCounterLocals => (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell ({} : Frame) 6 (some (Value.int false 64 s.local6))) 27 (some (Value.int false 64 s.started))) 29 (some (Value.int false 64 s.local29))) 44 (some (Value.int false 64 s.local44))) 85 (some (Value.int false 64 s.local85))))
    (parallelCounter_loop88_comm [] [] env {} x25 s (by simp [env, Env.set]) (by simp [env, Env.set]))
    (execLoop_ok _ 88 _ env [87] [] (by simp [wfBody, wfInst, wfCases]))

theorem parallelCounter_loop88 (args : List Value) (slots : List (InstId × Zig.Ptr)) (env : Env) (st : Frame) (B : Array Inst) (hB : B = #[⟨89, 9, (.load (.inst 85))⟩,
    ⟨90, 2, (.block #[⟨91, 11, (.bitcast false (.inst 89))⟩,
    ⟨92, 12, (.cmp .lt (.inst 91) (.int 11 (4 : Int)))⟩,
    ⟨93, 10, (.condBr (.inst 92) #[⟨141, 2, (.line 12)⟩,
    ⟨94, 24, (.ptrElemVal (.inst 25) (.inst 89))⟩,
    ⟨142, 2, (.line 12)⟩,
    ⟨95, 2, (.call (.func "Thread.join" false none) #[(.inst 94)])⟩,
    ⟨143, 2, (.line 12)⟩,
    ⟨144, 2, (.dbg none none)⟩,
    ⟨96, 10, (.br 90 .void)⟩] #[⟨97, 10, (.br 87 .void)⟩])⟩])⟩,
    ⟨98, 9, (.arith .add .unchecked (.inst 89) (.int 9 (1 : Int)))⟩,
    ⟨99, 2, (.store (.inst 85) (.inst 98))⟩,
    ⟨100, 10, (.repeat 88)⟩])
    (x25 : Zig.Ptr) (s : Threads.parallelCounterLocals)
    (h : env 25 = some (16, (Value.ptr x25)) ∧ env 85 = some (8, (.cell 85 8 [])) ∧ st.cells 6 = some (Value.int false 64 s.local6) ∧ st.cells 27 = some (Value.int false 64 s.started) ∧ st.cells 29 = some (Value.int false 64 s.local29) ∧ st.cells 44 = some (Value.int false 64 s.local44) ∧ st.cells 85 = some (Value.int false 64 s.local85)) :
    (execLoop ⟨program, air_parallelCounter, args, genC, (fun _ => none), slots⟩ 88 B env).run st =
      mapRes enc_parallelCounter (fun s : Threads.parallelCounterLocals => (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell st 6 (some (Value.int false 64 s.local6))) 27 (some (Value.int false 64 s.started))) 29 (some (Value.int false 64 s.local29))) 44 (some (Value.int false 64 s.local44))) 85 (some (Value.int false 64 s.local85)))) <$>
        (Zig.loop (Threads.parallelCounter.loop88 x25) Threads.parallelCounter.again88).run s := by
  subst hB
  obtain ⟨h25, h85, hc6, hc27, hc29, hc44, hc85⟩ := h
  have e : (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell st 6 (some (Value.int false 64 s.local6))) 27 (some (Value.int false 64 s.started))) 29 (some (Value.int false 64 s.local29))) 44 (some (Value.int false 64 s.local44))) 85 (some (Value.int false 64 s.local85))) = st := by rw [Frame.setCell_eq _ _ _ hc6, Frame.setCell_eq _ _ _ hc27, Frame.setCell_eq _ _ _ hc29, Frame.setCell_eq _ _ _ hc44, Frame.setCell_eq _ _ _ hc85]
  conv => lhs; rw [← e]
  exact parallelCounter_loop88_comm args slots env st x25 s h25 h85

set_option maxHeartbeats 1800000 in
theorem parallelCounter_loop59_body (args : List Value) (slots : List (InstId × Zig.Ptr)) (env : Env) (st : Frame) (x56 : Zig.Slice) (x57 : BitVec 64)
    (s : Threads.parallelCounterLocals) (h56 : env 56 = some (28, (Value.slice x56))) (h57 : env 57 = some (9, (Value.int false 64 x57))) (h44 : env 44 = some (8, (.cell 44 8 []))) :
    (execIteration ⟨program, air_parallelCounter, args, genC, (fun _ => none), slots⟩ (Array.toList #[⟨60, 9, (.load (.inst 44))⟩,
    ⟨61, 2, (.block #[⟨62, 11, (.bitcast false (.inst 60))⟩,
    ⟨63, 11, (.bitcast false (.inst 57))⟩,
    ⟨64, 12, (.cmp .lt (.inst 62) (.inst 63))⟩,
    ⟨65, 10, (.condBr (.inst 64) #[⟨66, 24, (.sliceElemVal (.inst 56) (.inst 60))⟩,
    ⟨130, 2, (.dbg (some "h") (some (.inst 66)))⟩,
    ⟨131, 2, (.line 7)⟩,
    ⟨132, 2, (.line 7)⟩,
    ⟨67, 2, (.call (.func "Thread.join" false none) #[(.inst 66)])⟩,
    ⟨133, 2, (.line 7)⟩,
    ⟨134, 2, (.dbg none none)⟩,
    ⟨68, 10, (.br 61 .void)⟩] #[⟨69, 10, (.br 58 .void)⟩])⟩])⟩,
    ⟨70, 9, (.arith .add .unchecked (.inst 60) (.int 9 (1 : Int)))⟩,
    ⟨71, 2, (.store (.inst 44) (.inst 70))⟩,
    ⟨72, 10, (.repeat 59)⟩]) env).run (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell st 6 (some (Value.int false 64 s.local6))) 27 (some (Value.int false 64 s.started))) 29 (some (Value.int false 64 s.local29))) 44 (some (Value.int false 64 s.local44))) 85 (some (Value.int false 64 s.local85))) =
      (fun r => (enc_parallelCounter r.1, (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell st 6 (some (Value.int false 64 r.2.local6))) 27 (some (Value.int false 64 r.2.started))) 29 (some (Value.int false 64 r.2.local29))) 44 (some (Value.int false 64 r.2.local44))) 85 (some (Value.int false 64 r.2.local85))))) <$> (Threads.parallelCounter.loop59 x56 x57).run s := by
  conv => rhs; rw [Threads.parallelCounter.loop59]
  simp (implicitDefEqProofs := false) (maxSteps := 2000000) only [air_parallelCounter_name, air_parallelCounter_dialect, air_parallelCounter_body, air_parallelCounter_types, air_parallelCounter_layouts, air_parallelCounter_params, air_parallelCounter_abiCalls, air_parallelCounter_ioModel, air_sem, enc_parallelCounter, policy_parallelCounter, entry_parallelCounter, frame_parallelCounter, Renumber.execFuncAt, Renumber.execFuncVAt, Renumber.selFrame, air_parallelCounter_atomic0, air_parallelCounter_init1, air_parallelCounter_sentinel19, spawn_policy, Option.toList_none, Value.items?_ofList, target_bump, source_6, callee_1, bound_1, callee_3, bound_3, callee_5, bound_5, callee_6, Cert.after_loop, Cert.after_dispatch, mapRes, id_eq, h56, h57, h44, Env.val, Frame.cell]
  all_goals repeat (first
    | with_reducible rfl
    | (rw [checkSliceEnd_of ?bound]; (case bound => simp (config := { failIfUnchanged := false }) only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega); simp only [Zig.CNorm.liftMem_pure, pure_bind])
    | (rw [checkCopyLen_of ?bound]; (case bound => simp (config := { failIfUnchanged := false }) only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega); simp only [Zig.CNorm.liftMem_pure, pure_bind])
    | (with_reducible refine memcpy_countC_map ?count ..; (case count => simp (config := { failIfUnchanged := false }) only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega))
    | (with_reducible refine (memcpy_countC (by omega) ..).trans ?_)
    | (with_reducible refine bind_congr_pureC fun _ h => ?_; first | (with_reducible replace h := add_ok h; simp (config := { failIfUnchanged := false }) only [le_toNat, lt_toNat, eq_toNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h) | (with_reducible replace h := sub_ok h; simp (config := { failIfUnchanged := false }) only [le_toNat, lt_toNat, eq_toNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h))
    | (with_reducible refine ite_congr rfl (fun h => ?_) fun h => ?_ <;> simp (config := { failIfUnchanged := false }) only [le_toNat, lt_toNat, eq_toNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h)
    | (refine bind_congr (Prod.forall.2 fun _ _ => ?_); try dsimp only)
    | (with_reducible refine bind_congr fun _ => ?_)
    | (with_reducible refine ite_congr rfl (fun _ => ?_) fun _ => ?_)
    | (split <;> simp (config := { failIfUnchanged := false }) (implicitDefEqProofs := false) (maxSteps := 2000000) only [air_parallelCounter_name, air_parallelCounter_dialect, air_parallelCounter_body, air_parallelCounter_types, air_parallelCounter_layouts, air_parallelCounter_params, air_parallelCounter_abiCalls, air_parallelCounter_ioModel, air_sem, enc_parallelCounter, policy_parallelCounter, entry_parallelCounter, frame_parallelCounter, Renumber.execFuncAt, Renumber.execFuncVAt, Renumber.selFrame, air_parallelCounter_atomic0, air_parallelCounter_init1, air_parallelCounter_sentinel19, spawn_policy, Option.toList_none, Value.items?_ofList, target_bump, source_6, callee_1, bound_1, callee_3, bound_3, callee_5, bound_5, callee_6, Cert.after_loop, Cert.after_dispatch, mapRes, id_eq, h56, h57, h44, Env.val, Frame.cell, Exit.again, exitOk])
    | rfl)

theorem parallelCounter_loop59_comm (args : List Value) (slots : List (InstId × Zig.Ptr)) (env : Env) (st : Frame) (x56 : Zig.Slice) (x57 : BitVec 64)
    (s : Threads.parallelCounterLocals) (h56 : env 56 = some (28, (Value.slice x56))) (h57 : env 57 = some (9, (Value.int false 64 x57))) (h44 : env 44 = some (8, (.cell 44 8 []))) :
    (execLoop ⟨program, air_parallelCounter, args, genC, (fun _ => none), slots⟩ 59 #[⟨60, 9, (.load (.inst 44))⟩,
    ⟨61, 2, (.block #[⟨62, 11, (.bitcast false (.inst 60))⟩,
    ⟨63, 11, (.bitcast false (.inst 57))⟩,
    ⟨64, 12, (.cmp .lt (.inst 62) (.inst 63))⟩,
    ⟨65, 10, (.condBr (.inst 64) #[⟨66, 24, (.sliceElemVal (.inst 56) (.inst 60))⟩,
    ⟨130, 2, (.dbg (some "h") (some (.inst 66)))⟩,
    ⟨131, 2, (.line 7)⟩,
    ⟨132, 2, (.line 7)⟩,
    ⟨67, 2, (.call (.func "Thread.join" false none) #[(.inst 66)])⟩,
    ⟨133, 2, (.line 7)⟩,
    ⟨134, 2, (.dbg none none)⟩,
    ⟨68, 10, (.br 61 .void)⟩] #[⟨69, 10, (.br 58 .void)⟩])⟩])⟩,
    ⟨70, 9, (.arith .add .unchecked (.inst 60) (.int 9 (1 : Int)))⟩,
    ⟨71, 2, (.store (.inst 44) (.inst 70))⟩,
    ⟨72, 10, (.repeat 59)⟩] env).run (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell st 6 (some (Value.int false 64 s.local6))) 27 (some (Value.int false 64 s.started))) 29 (some (Value.int false 64 s.local29))) 44 (some (Value.int false 64 s.local44))) 85 (some (Value.int false 64 s.local85))) =
      mapRes enc_parallelCounter (fun s : Threads.parallelCounterLocals => (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell st 6 (some (Value.int false 64 s.local6))) 27 (some (Value.int false 64 s.started))) 29 (some (Value.int false 64 s.local29))) 44 (some (Value.int false 64 s.local44))) 85 (some (Value.int false 64 s.local85)))) <$> (Zig.loop (Threads.parallelCounter.loop59 x56 x57) Threads.parallelCounter.again59).run s := by
  unfold execLoop
  exact loop_comm _ _ (Exit.again 59) Threads.parallelCounter.again59 enc_parallelCounter (fun s : Threads.parallelCounterLocals => (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell st 6 (some (Value.int false 64 s.local6))) 27 (some (Value.int false 64 s.started))) 29 (some (Value.int false 64 s.local29))) 44 (some (Value.int false 64 s.local44))) 85 (some (Value.int false 64 s.local85))))
    (fun t => parallelCounter_loop59_body args slots env st x56 x57 t h56 h57 h44)
    (by intro e; cases e <;> rfl) s

theorem parallelCounter_loop59_exits (x56 : Zig.Slice) (x57 : BitVec 64) (s : Threads.parallelCounterLocals) :
    Returns (fun r => Exit.again 59 (enc_parallelCounter r.1) = false ∧ exitOk [58, 34, 31] [32] (enc_parallelCounter r.1) = true) ((Zig.loop (Threads.parallelCounter.loop59 x56 x57) Threads.parallelCounter.again59).run s) := by
  let env : Env := (Env.set (Env.set (Env.set (fun _ => none) 56 28 (Value.slice x56)) 57 9 (Value.int false 64 x57)) 44 8 (.cell 44 8 []))
  exact returns_transfer (P := fun e => Exit.again 59 e = false ∧ exitOk [58, 34, 31] [32] e = true) (F := fun s : Threads.parallelCounterLocals => (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell ({} : Frame) 6 (some (Value.int false 64 s.local6))) 27 (some (Value.int false 64 s.started))) 29 (some (Value.int false 64 s.local29))) 44 (some (Value.int false 64 s.local44))) 85 (some (Value.int false 64 s.local85))))
    (parallelCounter_loop59_comm [] [] env {} x56 x57 s (by simp [env, Env.set]) (by simp [env, Env.set]) (by simp [env, Env.set]))
    (execLoop_ok _ 59 _ env [58, 34, 31] [32] (by simp [wfBody, wfInst, wfCases]))

theorem parallelCounter_loop59 (args : List Value) (slots : List (InstId × Zig.Ptr)) (env : Env) (st : Frame) (B : Array Inst) (hB : B = #[⟨60, 9, (.load (.inst 44))⟩,
    ⟨61, 2, (.block #[⟨62, 11, (.bitcast false (.inst 60))⟩,
    ⟨63, 11, (.bitcast false (.inst 57))⟩,
    ⟨64, 12, (.cmp .lt (.inst 62) (.inst 63))⟩,
    ⟨65, 10, (.condBr (.inst 64) #[⟨66, 24, (.sliceElemVal (.inst 56) (.inst 60))⟩,
    ⟨130, 2, (.dbg (some "h") (some (.inst 66)))⟩,
    ⟨131, 2, (.line 7)⟩,
    ⟨132, 2, (.line 7)⟩,
    ⟨67, 2, (.call (.func "Thread.join" false none) #[(.inst 66)])⟩,
    ⟨133, 2, (.line 7)⟩,
    ⟨134, 2, (.dbg none none)⟩,
    ⟨68, 10, (.br 61 .void)⟩] #[⟨69, 10, (.br 58 .void)⟩])⟩])⟩,
    ⟨70, 9, (.arith .add .unchecked (.inst 60) (.int 9 (1 : Int)))⟩,
    ⟨71, 2, (.store (.inst 44) (.inst 70))⟩,
    ⟨72, 10, (.repeat 59)⟩])
    (x56 : Zig.Slice) (x57 : BitVec 64) (s : Threads.parallelCounterLocals)
    (h : env 56 = some (28, (Value.slice x56)) ∧ env 57 = some (9, (Value.int false 64 x57)) ∧ env 44 = some (8, (.cell 44 8 [])) ∧ st.cells 6 = some (Value.int false 64 s.local6) ∧ st.cells 27 = some (Value.int false 64 s.started) ∧ st.cells 29 = some (Value.int false 64 s.local29) ∧ st.cells 44 = some (Value.int false 64 s.local44) ∧ st.cells 85 = some (Value.int false 64 s.local85)) :
    (execLoop ⟨program, air_parallelCounter, args, genC, (fun _ => none), slots⟩ 59 B env).run st =
      mapRes enc_parallelCounter (fun s : Threads.parallelCounterLocals => (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell st 6 (some (Value.int false 64 s.local6))) 27 (some (Value.int false 64 s.started))) 29 (some (Value.int false 64 s.local29))) 44 (some (Value.int false 64 s.local44))) 85 (some (Value.int false 64 s.local85)))) <$>
        (Zig.loop (Threads.parallelCounter.loop59 x56 x57) Threads.parallelCounter.again59).run s := by
  subst hB
  obtain ⟨h56, h57, h44, hc6, hc27, hc29, hc44, hc85⟩ := h
  have e : (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell st 6 (some (Value.int false 64 s.local6))) 27 (some (Value.int false 64 s.started))) 29 (some (Value.int false 64 s.local29))) 44 (some (Value.int false 64 s.local44))) 85 (some (Value.int false 64 s.local85))) = st := by rw [Frame.setCell_eq _ _ _ hc6, Frame.setCell_eq _ _ _ hc27, Frame.setCell_eq _ _ _ hc29, Frame.setCell_eq _ _ _ hc44, Frame.setCell_eq _ _ _ hc85]
  conv => lhs; rw [← e]
  exact parallelCounter_loop59_comm args slots env st x56 x57 s h56 h57 h44

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 1616 in
theorem parallelCounter_loop32_body (args : List Value) (slots : List (InstId × Zig.Ptr)) (env : Env) (st : Frame) (x4 : Zig.Ptr) (x25 : Zig.Ptr)
    (s : Threads.parallelCounterLocals) (h4 : env 4 = some (6, (Value.ptr x4))) (h25 : env 25 = some (16, (Value.ptr x25))) (h27 : env 27 = some (8, (.cell 27 8 []))) (h29 : env 29 = some (8, (.cell 29 8 []))) :
    (execIteration ⟨program, air_parallelCounter, args, genC, (fun _ => none), slots⟩ (Array.toList #[⟨33, 9, (.load (.inst 29))⟩,
    ⟨34, 2, (.block #[⟨35, 11, (.bitcast false (.inst 33))⟩,
    ⟨36, 12, (.cmp .lt (.inst 35) (.int 11 (4 : Int)))⟩,
    ⟨37, 10, (.condBr (.inst 36) #[⟨38, 18, (.elemPtr (.inst 25) (.inst 33))⟩,
    ⟨123, 2, (.dbg (some "h") (some (.inst 38)))⟩,
    ⟨39, 13, (.elemPtr (.inst 4) (.inst 33))⟩,
    ⟨124, 2, (.dbg (some "c") (some (.inst 39)))⟩,
    ⟨125, 2, (.line 9)⟩,
    ⟨40, 19, (.aggregateInit #[(.inst 39)])⟩,
    ⟨126, 2, (.line 9)⟩,
    ⟨41, 20, (.call (.func "Thread.spawn__anon_0e83ec0d980d" false (some "threads.bump")) #[(.agg 22 #[(.int 9 (16777216 : Int)), (.optNull 23)]), (.inst 40)])⟩,
    ⟨42, 24, (.try (.inst 41) #[⟨43, 25, (.errCode (.inst 41))⟩,
    ⟨127, 2, (.line 7)⟩,
    ⟨44, 8, .alloc⟩,
    ⟨45, 2, (.store (.inst 44) (.int 9 (0 : Int)))⟩,
    ⟨128, 2, (.line 7)⟩,
    ⟨46, 9, (.load (.inst 27))⟩,
    ⟨129, 2, (.line 7)⟩,
    ⟨47, 26, (.bitcast false (.inst 25))⟩,
    ⟨48, 26, (.ptrAdd false (.inst 47) (.int 9 (0 : Int)))⟩,
    ⟨49, 9, (.arith .sub .unchecked (.inst 46) (.int 9 (0 : Int)))⟩,
    ⟨50, 12, (.cmp .le (.inst 46) (.int 9 (4 : Int)))⟩,
    ⟨51, 2, (.block #[⟨52, 10, (.condBr (.inst 50) #[⟨53, 10, (.br 51 .void)⟩] #[⟨54, 10, (.call (.func "debug.FullPanic((function 'defaultPanic')).outOfBounds" true none) #[(.inst 46), (.int 9 (4 : Int))])⟩,
    ⟨55, 10, .unreach⟩])⟩])⟩,
    ⟨56, 28, (.slice (.inst 48) (.inst 49))⟩,
    ⟨57, 9, (.sliceLen (.inst 56))⟩,
    ⟨58, 2, (.block #[⟨59, 10, (.loop #[⟨60, 9, (.load (.inst 44))⟩,
    ⟨61, 2, (.block #[⟨62, 11, (.bitcast false (.inst 60))⟩,
    ⟨63, 11, (.bitcast false (.inst 57))⟩,
    ⟨64, 12, (.cmp .lt (.inst 62) (.inst 63))⟩,
    ⟨65, 10, (.condBr (.inst 64) #[⟨66, 24, (.sliceElemVal (.inst 56) (.inst 60))⟩,
    ⟨130, 2, (.dbg (some "h") (some (.inst 66)))⟩,
    ⟨131, 2, (.line 7)⟩,
    ⟨132, 2, (.line 7)⟩,
    ⟨67, 2, (.call (.func "Thread.join" false none) #[(.inst 66)])⟩,
    ⟨133, 2, (.line 7)⟩,
    ⟨134, 2, (.dbg none none)⟩,
    ⟨68, 10, (.br 61 .void)⟩] #[⟨69, 10, (.br 58 .void)⟩])⟩])⟩,
    ⟨70, 9, (.arith .add .unchecked (.inst 60) (.int 9 (1 : Int)))⟩,
    ⟨71, 2, (.store (.inst 44) (.inst 70))⟩,
    ⟨72, 10, (.repeat 59)⟩])⟩])⟩,
    ⟨135, 2, (.line 9)⟩,
    ⟨73, 31, (.bitcast false (.inst 43))⟩,
    ⟨74, 1, (.wrapErr (.inst 73))⟩,
    ⟨75, 10, (.ret (.inst 74))⟩])⟩,
    ⟨76, 2, (.store (.inst 38) (.inst 42))⟩,
    ⟨136, 2, (.line 10)⟩,
    ⟨77, 9, (.load (.inst 27))⟩,
    ⟨137, 2, (.line 10)⟩,
    ⟨78, 9, (.arith .add .checked (.inst 77) (.int 9 (1 : Int)))⟩,
    ⟨79, 2, (.store (.inst 27) (.inst 78))⟩,
    ⟨138, 2, (.line 11)⟩,
    ⟨139, 2, (.dbg none none)⟩,
    ⟨80, 10, (.br 34 .void)⟩] #[⟨81, 10, (.br 31 .void)⟩])⟩])⟩,
    ⟨82, 9, (.arith .add .unchecked (.inst 33) (.int 9 (1 : Int)))⟩,
    ⟨83, 2, (.store (.inst 29) (.inst 82))⟩,
    ⟨84, 10, (.repeat 32)⟩]) env).run (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell st 6 (some (Value.int false 64 s.local6))) 27 (some (Value.int false 64 s.started))) 29 (some (Value.int false 64 s.local29))) 44 (some (Value.int false 64 s.local44))) 85 (some (Value.int false 64 s.local85))) =
      (fun r => (enc_parallelCounter r.1, (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell st 6 (some (Value.int false 64 r.2.local6))) 27 (some (Value.int false 64 r.2.started))) 29 (some (Value.int false 64 r.2.local29))) 44 (some (Value.int false 64 r.2.local44))) 85 (some (Value.int false 64 r.2.local85))))) <$> (Threads.parallelCounter.loop32 x4 x25).run s := by
  conv => rhs; rw [Threads.parallelCounter.loop32]
  simp (implicitDefEqProofs := false) (maxSteps := 2000000) only [air_parallelCounter_name, air_parallelCounter_dialect, air_parallelCounter_body, air_parallelCounter_types, air_parallelCounter_layouts, air_parallelCounter_params, air_parallelCounter_abiCalls, air_parallelCounter_ioModel, air_sem, enc_parallelCounter, policy_parallelCounter, entry_parallelCounter, frame_parallelCounter, Renumber.execFuncAt, Renumber.execFuncVAt, Renumber.selFrame, air_parallelCounter_atomic0, air_parallelCounter_init1, air_parallelCounter_sentinel19, spawn_policy, Option.toList_none, Value.items?_ofList, target_bump, source_6, callee_1, bound_1, callee_3, bound_3, callee_5, bound_5, callee_6, Cert.after_loop, Cert.after_dispatch, mapRes, id_eq, h4, h25, h27, h29, Env.val, Frame.cell]
  all_goals repeat (first
    | with_reducible rfl
    | ((try with_reducible refine Cert.loop_alone ?_); (first | with_reducible refine Cert.loop_bind (parallelCounter_loop59 _ _ _ _ _ rfl _ _ _ ?_) (parallelCounter_loop59_exits _ _ _) (id_map _) ?_ | with_reducible refine Cert.loop_map (parallelCounter_loop59 _ _ _ _ _ rfl _ _ _ ?_) (parallelCounter_loop59_exits _ _ _) (id_map _) ?_ | with_reducible refine Cert.loop_self (parallelCounter_loop59 _ _ _ _ _ rfl _ _ _ ?_) (parallelCounter_loop59_exits _ _ _) (id_map _) ?_)
       focus (first | exact True.intro | (simp (config := { failIfUnchanged := false }) (implicitDefEqProofs := false) (maxSteps := 2000000) only [air_parallelCounter_name, air_parallelCounter_dialect, air_parallelCounter_body, air_parallelCounter_types, air_parallelCounter_layouts, air_parallelCounter_params, air_parallelCounter_abiCalls, air_parallelCounter_ioModel, air_sem, enc_parallelCounter, policy_parallelCounter, entry_parallelCounter, frame_parallelCounter, Renumber.execFuncAt, Renumber.execFuncVAt, Renumber.selFrame, air_parallelCounter_atomic0, air_parallelCounter_init1, air_parallelCounter_sentinel19, spawn_policy, Option.toList_none, Value.items?_ofList, target_bump, source_6, callee_1, bound_1, callee_3, bound_3, callee_5, bound_5, callee_6, Cert.after_loop, Cert.after_dispatch, mapRes, id_eq, h4, h25, h27, h29, Env.val, Frame.cell, Exit.again, exitOk, and_self]; done))
       rintro ⟨e, s⟩ ⟨ha, hk⟩
       cases e <;> simp (config := { failIfUnchanged := false }) (implicitDefEqProofs := false) (maxSteps := 2000000) only [air_parallelCounter_name, air_parallelCounter_dialect, air_parallelCounter_body, air_parallelCounter_types, air_parallelCounter_layouts, air_parallelCounter_params, air_parallelCounter_abiCalls, air_parallelCounter_ioModel, air_sem, enc_parallelCounter, policy_parallelCounter, entry_parallelCounter, frame_parallelCounter, Renumber.execFuncAt, Renumber.execFuncVAt, Renumber.selFrame, air_parallelCounter_atomic0, air_parallelCounter_init1, air_parallelCounter_sentinel19, spawn_policy, Option.toList_none, Value.items?_ofList, target_bump, source_6, callee_1, bound_1, callee_3, bound_3, callee_5, bound_5, callee_6, Cert.after_loop, Cert.after_dispatch, mapRes, id_eq, h4, h25, h27, h29, Env.val, Frame.cell, Exit.again, exitOk] at ha hk ⊢)
    | (rw [checkSliceEnd_of ?bound]; (case bound => simp (config := { failIfUnchanged := false }) only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega); simp only [Zig.CNorm.liftMem_pure, pure_bind])
    | (rw [checkCopyLen_of ?bound]; (case bound => simp (config := { failIfUnchanged := false }) only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega); simp only [Zig.CNorm.liftMem_pure, pure_bind])
    | (with_reducible refine memcpy_countC_map ?count ..; (case count => simp (config := { failIfUnchanged := false }) only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega))
    | (with_reducible refine (memcpy_countC (by omega) ..).trans ?_)
    | (with_reducible refine bind_congr_pureC fun _ h => ?_; first | (with_reducible replace h := add_ok h; simp (config := { failIfUnchanged := false }) only [le_toNat, lt_toNat, eq_toNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h) | (with_reducible replace h := sub_ok h; simp (config := { failIfUnchanged := false }) only [le_toNat, lt_toNat, eq_toNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h))
    | (with_reducible refine ite_congr rfl (fun h => ?_) fun h => ?_ <;> simp (config := { failIfUnchanged := false }) only [le_toNat, lt_toNat, eq_toNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h)
    | (refine bind_congr (Prod.forall.2 fun _ _ => ?_); try dsimp only)
    | (with_reducible refine bind_congr fun _ => ?_)
    | (with_reducible refine ite_congr rfl (fun _ => ?_) fun _ => ?_)
    | (split <;> simp (config := { failIfUnchanged := false }) (implicitDefEqProofs := false) (maxSteps := 2000000) only [air_parallelCounter_name, air_parallelCounter_dialect, air_parallelCounter_body, air_parallelCounter_types, air_parallelCounter_layouts, air_parallelCounter_params, air_parallelCounter_abiCalls, air_parallelCounter_ioModel, air_sem, enc_parallelCounter, policy_parallelCounter, entry_parallelCounter, frame_parallelCounter, Renumber.execFuncAt, Renumber.execFuncVAt, Renumber.selFrame, air_parallelCounter_atomic0, air_parallelCounter_init1, air_parallelCounter_sentinel19, spawn_policy, Option.toList_none, Value.items?_ofList, target_bump, source_6, callee_1, bound_1, callee_3, bound_3, callee_5, bound_5, callee_6, Cert.after_loop, Cert.after_dispatch, mapRes, id_eq, h4, h25, h27, h29, Env.val, Frame.cell, Exit.again, exitOk])
    | rfl)

theorem parallelCounter_loop32_comm (args : List Value) (slots : List (InstId × Zig.Ptr)) (env : Env) (st : Frame) (x4 : Zig.Ptr) (x25 : Zig.Ptr)
    (s : Threads.parallelCounterLocals) (h4 : env 4 = some (6, (Value.ptr x4))) (h25 : env 25 = some (16, (Value.ptr x25))) (h27 : env 27 = some (8, (.cell 27 8 []))) (h29 : env 29 = some (8, (.cell 29 8 []))) :
    (execLoop ⟨program, air_parallelCounter, args, genC, (fun _ => none), slots⟩ 32 #[⟨33, 9, (.load (.inst 29))⟩,
    ⟨34, 2, (.block #[⟨35, 11, (.bitcast false (.inst 33))⟩,
    ⟨36, 12, (.cmp .lt (.inst 35) (.int 11 (4 : Int)))⟩,
    ⟨37, 10, (.condBr (.inst 36) #[⟨38, 18, (.elemPtr (.inst 25) (.inst 33))⟩,
    ⟨123, 2, (.dbg (some "h") (some (.inst 38)))⟩,
    ⟨39, 13, (.elemPtr (.inst 4) (.inst 33))⟩,
    ⟨124, 2, (.dbg (some "c") (some (.inst 39)))⟩,
    ⟨125, 2, (.line 9)⟩,
    ⟨40, 19, (.aggregateInit #[(.inst 39)])⟩,
    ⟨126, 2, (.line 9)⟩,
    ⟨41, 20, (.call (.func "Thread.spawn__anon_0e83ec0d980d" false (some "threads.bump")) #[(.agg 22 #[(.int 9 (16777216 : Int)), (.optNull 23)]), (.inst 40)])⟩,
    ⟨42, 24, (.try (.inst 41) #[⟨43, 25, (.errCode (.inst 41))⟩,
    ⟨127, 2, (.line 7)⟩,
    ⟨44, 8, .alloc⟩,
    ⟨45, 2, (.store (.inst 44) (.int 9 (0 : Int)))⟩,
    ⟨128, 2, (.line 7)⟩,
    ⟨46, 9, (.load (.inst 27))⟩,
    ⟨129, 2, (.line 7)⟩,
    ⟨47, 26, (.bitcast false (.inst 25))⟩,
    ⟨48, 26, (.ptrAdd false (.inst 47) (.int 9 (0 : Int)))⟩,
    ⟨49, 9, (.arith .sub .unchecked (.inst 46) (.int 9 (0 : Int)))⟩,
    ⟨50, 12, (.cmp .le (.inst 46) (.int 9 (4 : Int)))⟩,
    ⟨51, 2, (.block #[⟨52, 10, (.condBr (.inst 50) #[⟨53, 10, (.br 51 .void)⟩] #[⟨54, 10, (.call (.func "debug.FullPanic((function 'defaultPanic')).outOfBounds" true none) #[(.inst 46), (.int 9 (4 : Int))])⟩,
    ⟨55, 10, .unreach⟩])⟩])⟩,
    ⟨56, 28, (.slice (.inst 48) (.inst 49))⟩,
    ⟨57, 9, (.sliceLen (.inst 56))⟩,
    ⟨58, 2, (.block #[⟨59, 10, (.loop #[⟨60, 9, (.load (.inst 44))⟩,
    ⟨61, 2, (.block #[⟨62, 11, (.bitcast false (.inst 60))⟩,
    ⟨63, 11, (.bitcast false (.inst 57))⟩,
    ⟨64, 12, (.cmp .lt (.inst 62) (.inst 63))⟩,
    ⟨65, 10, (.condBr (.inst 64) #[⟨66, 24, (.sliceElemVal (.inst 56) (.inst 60))⟩,
    ⟨130, 2, (.dbg (some "h") (some (.inst 66)))⟩,
    ⟨131, 2, (.line 7)⟩,
    ⟨132, 2, (.line 7)⟩,
    ⟨67, 2, (.call (.func "Thread.join" false none) #[(.inst 66)])⟩,
    ⟨133, 2, (.line 7)⟩,
    ⟨134, 2, (.dbg none none)⟩,
    ⟨68, 10, (.br 61 .void)⟩] #[⟨69, 10, (.br 58 .void)⟩])⟩])⟩,
    ⟨70, 9, (.arith .add .unchecked (.inst 60) (.int 9 (1 : Int)))⟩,
    ⟨71, 2, (.store (.inst 44) (.inst 70))⟩,
    ⟨72, 10, (.repeat 59)⟩])⟩])⟩,
    ⟨135, 2, (.line 9)⟩,
    ⟨73, 31, (.bitcast false (.inst 43))⟩,
    ⟨74, 1, (.wrapErr (.inst 73))⟩,
    ⟨75, 10, (.ret (.inst 74))⟩])⟩,
    ⟨76, 2, (.store (.inst 38) (.inst 42))⟩,
    ⟨136, 2, (.line 10)⟩,
    ⟨77, 9, (.load (.inst 27))⟩,
    ⟨137, 2, (.line 10)⟩,
    ⟨78, 9, (.arith .add .checked (.inst 77) (.int 9 (1 : Int)))⟩,
    ⟨79, 2, (.store (.inst 27) (.inst 78))⟩,
    ⟨138, 2, (.line 11)⟩,
    ⟨139, 2, (.dbg none none)⟩,
    ⟨80, 10, (.br 34 .void)⟩] #[⟨81, 10, (.br 31 .void)⟩])⟩])⟩,
    ⟨82, 9, (.arith .add .unchecked (.inst 33) (.int 9 (1 : Int)))⟩,
    ⟨83, 2, (.store (.inst 29) (.inst 82))⟩,
    ⟨84, 10, (.repeat 32)⟩] env).run (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell st 6 (some (Value.int false 64 s.local6))) 27 (some (Value.int false 64 s.started))) 29 (some (Value.int false 64 s.local29))) 44 (some (Value.int false 64 s.local44))) 85 (some (Value.int false 64 s.local85))) =
      mapRes enc_parallelCounter (fun s : Threads.parallelCounterLocals => (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell st 6 (some (Value.int false 64 s.local6))) 27 (some (Value.int false 64 s.started))) 29 (some (Value.int false 64 s.local29))) 44 (some (Value.int false 64 s.local44))) 85 (some (Value.int false 64 s.local85)))) <$> (Zig.loop (Threads.parallelCounter.loop32 x4 x25) Threads.parallelCounter.again32).run s := by
  unfold execLoop
  exact loop_comm _ _ (Exit.again 32) Threads.parallelCounter.again32 enc_parallelCounter (fun s : Threads.parallelCounterLocals => (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell st 6 (some (Value.int false 64 s.local6))) 27 (some (Value.int false 64 s.started))) 29 (some (Value.int false 64 s.local29))) 44 (some (Value.int false 64 s.local44))) 85 (some (Value.int false 64 s.local85))))
    (fun t => parallelCounter_loop32_body args slots env st x4 x25 t h4 h25 h27 h29)
    (by intro e; cases e <;> rfl) s

theorem parallelCounter_loop32_exits (x4 : Zig.Ptr) (x25 : Zig.Ptr) (s : Threads.parallelCounterLocals) :
    Returns (fun r => Exit.again 32 (enc_parallelCounter r.1) = false ∧ exitOk [31] [] (enc_parallelCounter r.1) = true) ((Zig.loop (Threads.parallelCounter.loop32 x4 x25) Threads.parallelCounter.again32).run s) := by
  let env : Env := (Env.set (Env.set (Env.set (Env.set (fun _ => none) 4 6 (Value.ptr x4)) 25 16 (Value.ptr x25)) 27 8 (.cell 27 8 [])) 29 8 (.cell 29 8 []))
  exact returns_transfer (P := fun e => Exit.again 32 e = false ∧ exitOk [31] [] e = true) (F := fun s : Threads.parallelCounterLocals => (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell ({} : Frame) 6 (some (Value.int false 64 s.local6))) 27 (some (Value.int false 64 s.started))) 29 (some (Value.int false 64 s.local29))) 44 (some (Value.int false 64 s.local44))) 85 (some (Value.int false 64 s.local85))))
    (parallelCounter_loop32_comm [] [] env {} x4 x25 s (by simp [env, Env.set]) (by simp [env, Env.set]) (by simp [env, Env.set]) (by simp [env, Env.set]))
    (execLoop_ok _ 32 _ env [31] [] (by simp [wfBody, wfInst, wfCases]))

theorem parallelCounter_loop32 (args : List Value) (slots : List (InstId × Zig.Ptr)) (env : Env) (st : Frame) (B : Array Inst) (hB : B = #[⟨33, 9, (.load (.inst 29))⟩,
    ⟨34, 2, (.block #[⟨35, 11, (.bitcast false (.inst 33))⟩,
    ⟨36, 12, (.cmp .lt (.inst 35) (.int 11 (4 : Int)))⟩,
    ⟨37, 10, (.condBr (.inst 36) #[⟨38, 18, (.elemPtr (.inst 25) (.inst 33))⟩,
    ⟨123, 2, (.dbg (some "h") (some (.inst 38)))⟩,
    ⟨39, 13, (.elemPtr (.inst 4) (.inst 33))⟩,
    ⟨124, 2, (.dbg (some "c") (some (.inst 39)))⟩,
    ⟨125, 2, (.line 9)⟩,
    ⟨40, 19, (.aggregateInit #[(.inst 39)])⟩,
    ⟨126, 2, (.line 9)⟩,
    ⟨41, 20, (.call (.func "Thread.spawn__anon_0e83ec0d980d" false (some "threads.bump")) #[(.agg 22 #[(.int 9 (16777216 : Int)), (.optNull 23)]), (.inst 40)])⟩,
    ⟨42, 24, (.try (.inst 41) #[⟨43, 25, (.errCode (.inst 41))⟩,
    ⟨127, 2, (.line 7)⟩,
    ⟨44, 8, .alloc⟩,
    ⟨45, 2, (.store (.inst 44) (.int 9 (0 : Int)))⟩,
    ⟨128, 2, (.line 7)⟩,
    ⟨46, 9, (.load (.inst 27))⟩,
    ⟨129, 2, (.line 7)⟩,
    ⟨47, 26, (.bitcast false (.inst 25))⟩,
    ⟨48, 26, (.ptrAdd false (.inst 47) (.int 9 (0 : Int)))⟩,
    ⟨49, 9, (.arith .sub .unchecked (.inst 46) (.int 9 (0 : Int)))⟩,
    ⟨50, 12, (.cmp .le (.inst 46) (.int 9 (4 : Int)))⟩,
    ⟨51, 2, (.block #[⟨52, 10, (.condBr (.inst 50) #[⟨53, 10, (.br 51 .void)⟩] #[⟨54, 10, (.call (.func "debug.FullPanic((function 'defaultPanic')).outOfBounds" true none) #[(.inst 46), (.int 9 (4 : Int))])⟩,
    ⟨55, 10, .unreach⟩])⟩])⟩,
    ⟨56, 28, (.slice (.inst 48) (.inst 49))⟩,
    ⟨57, 9, (.sliceLen (.inst 56))⟩,
    ⟨58, 2, (.block #[⟨59, 10, (.loop #[⟨60, 9, (.load (.inst 44))⟩,
    ⟨61, 2, (.block #[⟨62, 11, (.bitcast false (.inst 60))⟩,
    ⟨63, 11, (.bitcast false (.inst 57))⟩,
    ⟨64, 12, (.cmp .lt (.inst 62) (.inst 63))⟩,
    ⟨65, 10, (.condBr (.inst 64) #[⟨66, 24, (.sliceElemVal (.inst 56) (.inst 60))⟩,
    ⟨130, 2, (.dbg (some "h") (some (.inst 66)))⟩,
    ⟨131, 2, (.line 7)⟩,
    ⟨132, 2, (.line 7)⟩,
    ⟨67, 2, (.call (.func "Thread.join" false none) #[(.inst 66)])⟩,
    ⟨133, 2, (.line 7)⟩,
    ⟨134, 2, (.dbg none none)⟩,
    ⟨68, 10, (.br 61 .void)⟩] #[⟨69, 10, (.br 58 .void)⟩])⟩])⟩,
    ⟨70, 9, (.arith .add .unchecked (.inst 60) (.int 9 (1 : Int)))⟩,
    ⟨71, 2, (.store (.inst 44) (.inst 70))⟩,
    ⟨72, 10, (.repeat 59)⟩])⟩])⟩,
    ⟨135, 2, (.line 9)⟩,
    ⟨73, 31, (.bitcast false (.inst 43))⟩,
    ⟨74, 1, (.wrapErr (.inst 73))⟩,
    ⟨75, 10, (.ret (.inst 74))⟩])⟩,
    ⟨76, 2, (.store (.inst 38) (.inst 42))⟩,
    ⟨136, 2, (.line 10)⟩,
    ⟨77, 9, (.load (.inst 27))⟩,
    ⟨137, 2, (.line 10)⟩,
    ⟨78, 9, (.arith .add .checked (.inst 77) (.int 9 (1 : Int)))⟩,
    ⟨79, 2, (.store (.inst 27) (.inst 78))⟩,
    ⟨138, 2, (.line 11)⟩,
    ⟨139, 2, (.dbg none none)⟩,
    ⟨80, 10, (.br 34 .void)⟩] #[⟨81, 10, (.br 31 .void)⟩])⟩])⟩,
    ⟨82, 9, (.arith .add .unchecked (.inst 33) (.int 9 (1 : Int)))⟩,
    ⟨83, 2, (.store (.inst 29) (.inst 82))⟩,
    ⟨84, 10, (.repeat 32)⟩])
    (x4 : Zig.Ptr) (x25 : Zig.Ptr) (s : Threads.parallelCounterLocals)
    (h : env 4 = some (6, (Value.ptr x4)) ∧ env 25 = some (16, (Value.ptr x25)) ∧ env 27 = some (8, (.cell 27 8 [])) ∧ env 29 = some (8, (.cell 29 8 [])) ∧ st.cells 6 = some (Value.int false 64 s.local6) ∧ st.cells 27 = some (Value.int false 64 s.started) ∧ st.cells 29 = some (Value.int false 64 s.local29) ∧ st.cells 44 = some (Value.int false 64 s.local44) ∧ st.cells 85 = some (Value.int false 64 s.local85)) :
    (execLoop ⟨program, air_parallelCounter, args, genC, (fun _ => none), slots⟩ 32 B env).run st =
      mapRes enc_parallelCounter (fun s : Threads.parallelCounterLocals => (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell st 6 (some (Value.int false 64 s.local6))) 27 (some (Value.int false 64 s.started))) 29 (some (Value.int false 64 s.local29))) 44 (some (Value.int false 64 s.local44))) 85 (some (Value.int false 64 s.local85)))) <$>
        (Zig.loop (Threads.parallelCounter.loop32 x4 x25) Threads.parallelCounter.again32).run s := by
  subst hB
  obtain ⟨h4, h25, h27, h29, hc6, hc27, hc29, hc44, hc85⟩ := h
  have e : (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell st 6 (some (Value.int false 64 s.local6))) 27 (some (Value.int false 64 s.started))) 29 (some (Value.int false 64 s.local29))) 44 (some (Value.int false 64 s.local44))) 85 (some (Value.int false 64 s.local85))) = st := by rw [Frame.setCell_eq _ _ _ hc6, Frame.setCell_eq _ _ _ hc27, Frame.setCell_eq _ _ _ hc29, Frame.setCell_eq _ _ _ hc44, Frame.setCell_eq _ _ _ hc85]
  conv => lhs; rw [← e]
  exact parallelCounter_loop32_comm args slots env st x4 x25 s h4 h25 h27 h29

set_option maxHeartbeats 1800000 in
theorem parallelCounter_loop9_body (args : List Value) (slots : List (InstId × Zig.Ptr)) (env : Env) (st : Frame) (x0 : BitVec 32) (x1 : Zig.Ptr) (x4 : Zig.Ptr)
    (s : Threads.parallelCounterLocals) (h0 : env 0 = some (0, (Value.int false 32 x0))) (h1 : env 1 = some (3, (Value.ptr x1))) (h4 : env 4 = some (6, (Value.ptr x4))) (h6 : env 6 = some (8, (.cell 6 8 []))) :
    (execIteration ⟨program, air_parallelCounter, args, genC, (fun _ => none), slots⟩ (Array.toList #[⟨10, 9, (.load (.inst 6))⟩,
    ⟨11, 2, (.block #[⟨12, 11, (.bitcast false (.inst 10))⟩,
    ⟨13, 12, (.cmp .lt (.inst 12) (.int 11 (4 : Int)))⟩,
    ⟨14, 10, (.condBr (.inst 13) #[⟨15, 13, (.elemPtr (.inst 4) (.inst 10))⟩,
    ⟨114, 2, (.dbg (some "c") (some (.inst 15)))⟩,
    ⟨115, 2, (.line 4)⟩,
    ⟨16, 14, (.fieldPtr (.inst 15) 0)⟩,
    ⟨17, 2, (.store (.inst 16) (.inst 1))⟩,
    ⟨18, 15, (.fieldPtr (.inst 15) 1)⟩,
    ⟨19, 2, (.store (.inst 18) (.inst 0))⟩,
    ⟨116, 2, (.line 4)⟩,
    ⟨117, 2, (.dbg none none)⟩,
    ⟨20, 10, (.br 11 .void)⟩] #[⟨21, 10, (.br 8 .void)⟩])⟩])⟩,
    ⟨22, 9, (.arith .add .unchecked (.inst 10) (.int 9 (1 : Int)))⟩,
    ⟨23, 2, (.store (.inst 6) (.inst 22))⟩,
    ⟨24, 10, (.repeat 9)⟩]) env).run (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell st 6 (some (Value.int false 64 s.local6))) 27 (some (Value.int false 64 s.started))) 29 (some (Value.int false 64 s.local29))) 44 (some (Value.int false 64 s.local44))) 85 (some (Value.int false 64 s.local85))) =
      (fun r => (enc_parallelCounter r.1, (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell st 6 (some (Value.int false 64 r.2.local6))) 27 (some (Value.int false 64 r.2.started))) 29 (some (Value.int false 64 r.2.local29))) 44 (some (Value.int false 64 r.2.local44))) 85 (some (Value.int false 64 r.2.local85))))) <$> (Threads.parallelCounter.loop9 x0 x1 x4).run s := by
  conv => rhs; rw [Threads.parallelCounter.loop9]
  simp (implicitDefEqProofs := false) (maxSteps := 2000000) only [air_parallelCounter_name, air_parallelCounter_dialect, air_parallelCounter_body, air_parallelCounter_types, air_parallelCounter_layouts, air_parallelCounter_params, air_parallelCounter_abiCalls, air_parallelCounter_ioModel, air_sem, enc_parallelCounter, policy_parallelCounter, entry_parallelCounter, frame_parallelCounter, Renumber.execFuncAt, Renumber.execFuncVAt, Renumber.selFrame, air_parallelCounter_atomic0, air_parallelCounter_init1, air_parallelCounter_sentinel19, spawn_policy, Option.toList_none, Value.items?_ofList, target_bump, source_6, callee_1, bound_1, callee_3, bound_3, callee_5, bound_5, callee_6, Cert.after_loop, Cert.after_dispatch, mapRes, id_eq, h0, h1, h4, h6, Env.val, Frame.cell]
  all_goals repeat (first
    | with_reducible rfl
    | (rw [checkSliceEnd_of ?bound]; (case bound => simp (config := { failIfUnchanged := false }) only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega); simp only [Zig.CNorm.liftMem_pure, pure_bind])
    | (rw [checkCopyLen_of ?bound]; (case bound => simp (config := { failIfUnchanged := false }) only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega); simp only [Zig.CNorm.liftMem_pure, pure_bind])
    | (with_reducible refine memcpy_countC_map ?count ..; (case count => simp (config := { failIfUnchanged := false }) only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega))
    | (with_reducible refine (memcpy_countC (by omega) ..).trans ?_)
    | (with_reducible refine bind_congr_pureC fun _ h => ?_; first | (with_reducible replace h := add_ok h; simp (config := { failIfUnchanged := false }) only [le_toNat, lt_toNat, eq_toNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h) | (with_reducible replace h := sub_ok h; simp (config := { failIfUnchanged := false }) only [le_toNat, lt_toNat, eq_toNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h))
    | (with_reducible refine ite_congr rfl (fun h => ?_) fun h => ?_ <;> simp (config := { failIfUnchanged := false }) only [le_toNat, lt_toNat, eq_toNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h)
    | (refine bind_congr (Prod.forall.2 fun _ _ => ?_); try dsimp only)
    | (with_reducible refine bind_congr fun _ => ?_)
    | (with_reducible refine ite_congr rfl (fun _ => ?_) fun _ => ?_)
    | (split <;> simp (config := { failIfUnchanged := false }) (implicitDefEqProofs := false) (maxSteps := 2000000) only [air_parallelCounter_name, air_parallelCounter_dialect, air_parallelCounter_body, air_parallelCounter_types, air_parallelCounter_layouts, air_parallelCounter_params, air_parallelCounter_abiCalls, air_parallelCounter_ioModel, air_sem, enc_parallelCounter, policy_parallelCounter, entry_parallelCounter, frame_parallelCounter, Renumber.execFuncAt, Renumber.execFuncVAt, Renumber.selFrame, air_parallelCounter_atomic0, air_parallelCounter_init1, air_parallelCounter_sentinel19, spawn_policy, Option.toList_none, Value.items?_ofList, target_bump, source_6, callee_1, bound_1, callee_3, bound_3, callee_5, bound_5, callee_6, Cert.after_loop, Cert.after_dispatch, mapRes, id_eq, h0, h1, h4, h6, Env.val, Frame.cell, Exit.again, exitOk])
    | rfl)

set_option maxHeartbeats 1800000 in
/-- A round of the loop 9 of `threads.parallelCounter` keeps `handles`. -/
theorem parallelCounter_loop9_kept (x0 : BitVec 32) (x1 : Zig.Ptr) (x4 : Zig.Ptr) (s t : Threads.parallelCounterLocals) :
    (mapRes id (fun t : Threads.parallelCounterLocals => { t with handles := s.handles }) <$> (Threads.parallelCounter.loop9 x0 x1 x4).run ((fun t : Threads.parallelCounterLocals => { t with handles := s.handles }) t)) = ((Threads.parallelCounter.loop9 x0 x1 x4).run ((fun t : Threads.parallelCounterLocals => { t with handles := s.handles }) t)) := by
  rw [Threads.parallelCounter.loop9]
  simp (config := { failIfUnchanged := false }) (implicitDefEqProofs := false) (maxSteps := 2000000) only [air_sem, mapRes, id_eq]
  all_goals repeat (first
    | with_reducible rfl
    | (with_reducible refine Cert.kept_bind (g := mapRes id (fun t : Threads.parallelCounterLocals => { t with handles := s.handles })) ?own ?rest
       case' own => simp (config := { failIfUnchanged := false }) (implicitDefEqProofs := false) (maxSteps := 2000000) only [air_sem, mapRes, id_eq]
       case' rest => rintro ⟨e, u⟩; cases e <;> simp (config := { failIfUnchanged := false }) (implicitDefEqProofs := false) (maxSteps := 2000000) only [air_sem, mapRes, id_eq])
    | (refine bind_congr fun _ => ?_)
    | (refine ite_congr rfl (fun _ => ?_) fun _ => ?_)
    | (split <;> simp (config := { failIfUnchanged := false }) (implicitDefEqProofs := false) (maxSteps := 2000000) only [air_sem, mapRes, id_eq])
    | rfl)

theorem parallelCounter_loop9_all (x0 : BitVec 32) (x1 : Zig.Ptr) (x4 : Zig.Ptr) (s : Threads.parallelCounterLocals) :
    (Zig.loop (Cert.atKept (fun t : Threads.parallelCounterLocals => { t with handles := s.handles }) (Threads.parallelCounter.loop9 x0 x1 x4)) Threads.parallelCounter.again9).run s = (Zig.loop (Threads.parallelCounter.loop9 x0 x1 x4) Threads.parallelCounter.again9).run s ∧
      mapRes id (fun t : Threads.parallelCounterLocals => { t with handles := s.handles }) <$> (Zig.loop (Threads.parallelCounter.loop9 x0 x1 x4) Threads.parallelCounter.again9).run s = (Zig.loop (Threads.parallelCounter.loop9 x0 x1 x4) Threads.parallelCounter.again9).run s :=
  Cert.loop_kept (ρ := (fun t : Threads.parallelCounterLocals => { t with handles := s.handles })) (fun _ => rfl) (fun t => parallelCounter_loop9_kept x0 x1 x4 s t) s

theorem parallelCounter_loop9_keeps (x0 : BitVec 32) (x1 : Zig.Ptr) (x4 : Zig.Ptr) (s : Threads.parallelCounterLocals) : mapRes id (fun t : Threads.parallelCounterLocals => { t with handles := s.handles }) <$> (Zig.loop (Threads.parallelCounter.loop9 x0 x1 x4) Threads.parallelCounter.again9).run s = (Zig.loop (Threads.parallelCounter.loop9 x0 x1 x4) Threads.parallelCounter.again9).run s :=
  (parallelCounter_loop9_all x0 x1 x4 s).2

theorem parallelCounter_loop9_comm (args : List Value) (slots : List (InstId × Zig.Ptr)) (env : Env) (st : Frame) (x0 : BitVec 32) (x1 : Zig.Ptr) (x4 : Zig.Ptr)
    (s : Threads.parallelCounterLocals) (h0 : env 0 = some (0, (Value.int false 32 x0))) (h1 : env 1 = some (3, (Value.ptr x1))) (h4 : env 4 = some (6, (Value.ptr x4))) (h6 : env 6 = some (8, (.cell 6 8 []))) :
    (execLoop ⟨program, air_parallelCounter, args, genC, (fun _ => none), slots⟩ 9 #[⟨10, 9, (.load (.inst 6))⟩,
    ⟨11, 2, (.block #[⟨12, 11, (.bitcast false (.inst 10))⟩,
    ⟨13, 12, (.cmp .lt (.inst 12) (.int 11 (4 : Int)))⟩,
    ⟨14, 10, (.condBr (.inst 13) #[⟨15, 13, (.elemPtr (.inst 4) (.inst 10))⟩,
    ⟨114, 2, (.dbg (some "c") (some (.inst 15)))⟩,
    ⟨115, 2, (.line 4)⟩,
    ⟨16, 14, (.fieldPtr (.inst 15) 0)⟩,
    ⟨17, 2, (.store (.inst 16) (.inst 1))⟩,
    ⟨18, 15, (.fieldPtr (.inst 15) 1)⟩,
    ⟨19, 2, (.store (.inst 18) (.inst 0))⟩,
    ⟨116, 2, (.line 4)⟩,
    ⟨117, 2, (.dbg none none)⟩,
    ⟨20, 10, (.br 11 .void)⟩] #[⟨21, 10, (.br 8 .void)⟩])⟩])⟩,
    ⟨22, 9, (.arith .add .unchecked (.inst 10) (.int 9 (1 : Int)))⟩,
    ⟨23, 2, (.store (.inst 6) (.inst 22))⟩,
    ⟨24, 10, (.repeat 9)⟩] env).run (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell st 6 (some (Value.int false 64 s.local6))) 27 (some (Value.int false 64 s.started))) 29 (some (Value.int false 64 s.local29))) 44 (some (Value.int false 64 s.local44))) 85 (some (Value.int false 64 s.local85))) =
      mapRes enc_parallelCounter (fun s : Threads.parallelCounterLocals => (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell st 6 (some (Value.int false 64 s.local6))) 27 (some (Value.int false 64 s.started))) 29 (some (Value.int false 64 s.local29))) 44 (some (Value.int false 64 s.local44))) 85 (some (Value.int false 64 s.local85)))) <$> (Zig.loop (Threads.parallelCounter.loop9 x0 x1 x4) Threads.parallelCounter.again9).run s := by
  unfold execLoop
  refine Eq.trans ?_ (congrArg (fun y => (mapRes enc_parallelCounter (fun s : Threads.parallelCounterLocals => (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell st 6 (some (Value.int false 64 s.local6))) 27 (some (Value.int false 64 s.started))) 29 (some (Value.int false 64 s.local29))) 44 (some (Value.int false 64 s.local44))) 85 (some (Value.int false 64 s.local85))))) <$> y) (parallelCounter_loop9_all x0 x1 x4 s).1)
  exact loop_comm _ _ (Exit.again 9) Threads.parallelCounter.again9 enc_parallelCounter (fun s : Threads.parallelCounterLocals => (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell st 6 (some (Value.int false 64 s.local6))) 27 (some (Value.int false 64 s.started))) 29 (some (Value.int false 64 s.local29))) 44 (some (Value.int false 64 s.local44))) 85 (some (Value.int false 64 s.local85))))
    (fun t => Cert.round_kept (parallelCounter_loop9_body args slots env st x0 x1 x4 ((fun t : Threads.parallelCounterLocals => { t with handles := s.handles }) t) h0 h1 h4 h6))
    (by intro e; cases e <;> rfl) s

theorem parallelCounter_loop9_exits (x0 : BitVec 32) (x1 : Zig.Ptr) (x4 : Zig.Ptr) (s : Threads.parallelCounterLocals) :
    Returns (fun r => Exit.again 9 (enc_parallelCounter r.1) = false ∧ exitOk [8] [] (enc_parallelCounter r.1) = true) ((Zig.loop (Threads.parallelCounter.loop9 x0 x1 x4) Threads.parallelCounter.again9).run s) := by
  let env : Env := (Env.set (Env.set (Env.set (Env.set (fun _ => none) 0 0 (Value.int false 32 x0)) 1 3 (Value.ptr x1)) 4 6 (Value.ptr x4)) 6 8 (.cell 6 8 []))
  exact returns_transfer (P := fun e => Exit.again 9 e = false ∧ exitOk [8] [] e = true) (F := fun s : Threads.parallelCounterLocals => (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell ({} : Frame) 6 (some (Value.int false 64 s.local6))) 27 (some (Value.int false 64 s.started))) 29 (some (Value.int false 64 s.local29))) 44 (some (Value.int false 64 s.local44))) 85 (some (Value.int false 64 s.local85))))
    (parallelCounter_loop9_comm [] [] env {} x0 x1 x4 s (by simp [env, Env.set]) (by simp [env, Env.set]) (by simp [env, Env.set]) (by simp [env, Env.set]))
    (execLoop_ok _ 9 _ env [8] [] (by simp [wfBody, wfInst, wfCases]))

theorem parallelCounter_loop9 (args : List Value) (slots : List (InstId × Zig.Ptr)) (env : Env) (st : Frame) (B : Array Inst) (hB : B = #[⟨10, 9, (.load (.inst 6))⟩,
    ⟨11, 2, (.block #[⟨12, 11, (.bitcast false (.inst 10))⟩,
    ⟨13, 12, (.cmp .lt (.inst 12) (.int 11 (4 : Int)))⟩,
    ⟨14, 10, (.condBr (.inst 13) #[⟨15, 13, (.elemPtr (.inst 4) (.inst 10))⟩,
    ⟨114, 2, (.dbg (some "c") (some (.inst 15)))⟩,
    ⟨115, 2, (.line 4)⟩,
    ⟨16, 14, (.fieldPtr (.inst 15) 0)⟩,
    ⟨17, 2, (.store (.inst 16) (.inst 1))⟩,
    ⟨18, 15, (.fieldPtr (.inst 15) 1)⟩,
    ⟨19, 2, (.store (.inst 18) (.inst 0))⟩,
    ⟨116, 2, (.line 4)⟩,
    ⟨117, 2, (.dbg none none)⟩,
    ⟨20, 10, (.br 11 .void)⟩] #[⟨21, 10, (.br 8 .void)⟩])⟩])⟩,
    ⟨22, 9, (.arith .add .unchecked (.inst 10) (.int 9 (1 : Int)))⟩,
    ⟨23, 2, (.store (.inst 6) (.inst 22))⟩,
    ⟨24, 10, (.repeat 9)⟩])
    (x0 : BitVec 32) (x1 : Zig.Ptr) (x4 : Zig.Ptr) (s : Threads.parallelCounterLocals)
    (h : env 0 = some (0, (Value.int false 32 x0)) ∧ env 1 = some (3, (Value.ptr x1)) ∧ env 4 = some (6, (Value.ptr x4)) ∧ env 6 = some (8, (.cell 6 8 [])) ∧ st.cells 6 = some (Value.int false 64 s.local6) ∧ st.cells 27 = some (Value.int false 64 s.started) ∧ st.cells 29 = some (Value.int false 64 s.local29) ∧ st.cells 44 = some (Value.int false 64 s.local44) ∧ st.cells 85 = some (Value.int false 64 s.local85)) :
    (execLoop ⟨program, air_parallelCounter, args, genC, (fun _ => none), slots⟩ 9 B env).run st =
      mapRes enc_parallelCounter (fun s : Threads.parallelCounterLocals => (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell st 6 (some (Value.int false 64 s.local6))) 27 (some (Value.int false 64 s.started))) 29 (some (Value.int false 64 s.local29))) 44 (some (Value.int false 64 s.local44))) 85 (some (Value.int false 64 s.local85)))) <$>
        (Zig.loop (Threads.parallelCounter.loop9 x0 x1 x4) Threads.parallelCounter.again9).run s := by
  subst hB
  obtain ⟨h0, h1, h4, h6, hc6, hc27, hc29, hc44, hc85⟩ := h
  have e : (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell (Frame.setCell st 6 (some (Value.int false 64 s.local6))) 27 (some (Value.int false 64 s.started))) 29 (some (Value.int false 64 s.local29))) 44 (some (Value.int false 64 s.local44))) 85 (some (Value.int false 64 s.local85))) = st := by rw [Frame.setCell_eq _ _ _ hc6, Frame.setCell_eq _ _ _ hc27, Frame.setCell_eq _ _ _ hc29, Frame.setCell_eq _ _ _ hc44, Frame.setCell_eq _ _ _ hc85]
  conv => lhs; rw [← e]
  exact parallelCounter_loop9_comm args slots env st x0 x1 x4 s h0 h1 h4 h6

set_option maxHeartbeats 9400000 in
set_option maxRecDepth 2944 in
/-- `threads.parallelCounter`: the tree of the AIR semantics, with the generated program answering its calls, equals the generated definition's. -/
theorem parallelCounter_step (p0 : BitVec 32) :
    execFunc program genC air_parallelCounter [(Value.int false 32 p0)] =
      (fun v => (Value.ofExcept (fun x => (Value.int false 32 x)) v)) <$> Threads.parallelCounter p0 := by
  conv => rhs; rw [Threads.parallelCounter]
  rw [Renumber.execFunc_selectors [(85, (Value.int false 64 (default : Threads.parallelCounterLocals).local85)), (44, (Value.int false 64 (default : Threads.parallelCounterLocals).local44)), (29, (Value.int false 64 (default : Threads.parallelCounterLocals).local29)), (27, (Value.int false 64 (default : Threads.parallelCounterLocals).started))] program genC air_parallelCounter _ (.inl genC_cellFree)]
  simp (implicitDefEqProofs := false) (maxSteps := 2000000) only [air_parallelCounter_name, air_parallelCounter_dialect, air_parallelCounter_body, air_parallelCounter_types, air_parallelCounter_layouts, air_parallelCounter_params, air_parallelCounter_abiCalls, air_parallelCounter_ioModel, air_sem, enc_parallelCounter, policy_parallelCounter, entry_parallelCounter, frame_parallelCounter, Renumber.execFuncAt, Renumber.execFuncVAt, Renumber.selFrame, air_parallelCounter_atomic0, air_parallelCounter_init1, air_parallelCounter_sentinel19, spawn_policy, Option.toList_none, Value.items?_ofList, target_bump, source_6, callee_1, bound_1, callee_3, bound_3, callee_5, bound_5, callee_6, Cert.after_loop, Cert.after_dispatch, mapRes, id_eq, Env.val, Frame.cell]
  all_goals repeat (first
    | with_reducible rfl
    | ((try with_reducible refine Cert.loop_alone ?_); (first | with_reducible refine Cert.loop_bind (parallelCounter_loop88 _ _ _ _ _ rfl _ _ ?_) (parallelCounter_loop88_exits _ _) (id_map _) ?_ | with_reducible refine Cert.loop_map (parallelCounter_loop88 _ _ _ _ _ rfl _ _ ?_) (parallelCounter_loop88_exits _ _) (id_map _) ?_ | with_reducible refine Cert.loop_self (parallelCounter_loop88 _ _ _ _ _ rfl _ _ ?_) (parallelCounter_loop88_exits _ _) (id_map _) ?_ | with_reducible refine Cert.loop_bind (parallelCounter_loop32 _ _ _ _ _ rfl _ _ _ ?_) (parallelCounter_loop32_exits _ _ _) (id_map _) ?_ | with_reducible refine Cert.loop_map (parallelCounter_loop32 _ _ _ _ _ rfl _ _ _ ?_) (parallelCounter_loop32_exits _ _ _) (id_map _) ?_ | with_reducible refine Cert.loop_self (parallelCounter_loop32 _ _ _ _ _ rfl _ _ _ ?_) (parallelCounter_loop32_exits _ _ _) (id_map _) ?_ | with_reducible refine Cert.loop_bind (parallelCounter_loop9 _ _ _ _ _ rfl _ _ _ _ ?_) (parallelCounter_loop9_exits _ _ _ _) (parallelCounter_loop9_keeps _ _ _ _) ?_ | with_reducible refine Cert.loop_map (parallelCounter_loop9 _ _ _ _ _ rfl _ _ _ _ ?_) (parallelCounter_loop9_exits _ _ _ _) (parallelCounter_loop9_keeps _ _ _ _) ?_ | with_reducible refine Cert.loop_self (parallelCounter_loop9 _ _ _ _ _ rfl _ _ _ _ ?_) (parallelCounter_loop9_exits _ _ _ _) (parallelCounter_loop9_keeps _ _ _ _) ?_)
       focus (first | exact True.intro | (simp (config := { failIfUnchanged := false }) (implicitDefEqProofs := false) (maxSteps := 2000000) only [air_parallelCounter_name, air_parallelCounter_dialect, air_parallelCounter_body, air_parallelCounter_types, air_parallelCounter_layouts, air_parallelCounter_params, air_parallelCounter_abiCalls, air_parallelCounter_ioModel, air_sem, enc_parallelCounter, policy_parallelCounter, entry_parallelCounter, frame_parallelCounter, Renumber.execFuncAt, Renumber.execFuncVAt, Renumber.selFrame, air_parallelCounter_atomic0, air_parallelCounter_init1, air_parallelCounter_sentinel19, spawn_policy, Option.toList_none, Value.items?_ofList, target_bump, source_6, callee_1, bound_1, callee_3, bound_3, callee_5, bound_5, callee_6, Cert.after_loop, Cert.after_dispatch, mapRes, id_eq, Env.val, Frame.cell, Exit.again, exitOk, and_self]; done))
       rintro ⟨e, s⟩ ⟨ha, hk⟩
       cases e <;> simp (config := { failIfUnchanged := false }) (implicitDefEqProofs := false) (maxSteps := 2000000) only [air_parallelCounter_name, air_parallelCounter_dialect, air_parallelCounter_body, air_parallelCounter_types, air_parallelCounter_layouts, air_parallelCounter_params, air_parallelCounter_abiCalls, air_parallelCounter_ioModel, air_sem, enc_parallelCounter, policy_parallelCounter, entry_parallelCounter, frame_parallelCounter, Renumber.execFuncAt, Renumber.execFuncVAt, Renumber.selFrame, air_parallelCounter_atomic0, air_parallelCounter_init1, air_parallelCounter_sentinel19, spawn_policy, Option.toList_none, Value.items?_ofList, target_bump, source_6, callee_1, bound_1, callee_3, bound_3, callee_5, bound_5, callee_6, Cert.after_loop, Cert.after_dispatch, mapRes, id_eq, Env.val, Frame.cell, Exit.again, exitOk] at ha hk ⊢)
    | (rw [checkSliceEnd_of ?bound]; (case bound => simp (config := { failIfUnchanged := false }) only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega); simp only [Zig.CNorm.liftMem_pure, pure_bind])
    | (rw [checkCopyLen_of ?bound]; (case bound => simp (config := { failIfUnchanged := false }) only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega); simp only [Zig.CNorm.liftMem_pure, pure_bind])
    | (with_reducible refine memcpy_countC_map ?count ..; (case count => simp (config := { failIfUnchanged := false }) only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega))
    | (with_reducible refine (memcpy_countC (by omega) ..).trans ?_)
    | (with_reducible refine bind_congr_pureC fun _ h => ?_; first | (with_reducible replace h := add_ok h; simp (config := { failIfUnchanged := false }) only [le_toNat, lt_toNat, eq_toNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h) | (with_reducible replace h := sub_ok h; simp (config := { failIfUnchanged := false }) only [le_toNat, lt_toNat, eq_toNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h))
    | (with_reducible refine ite_congr rfl (fun h => ?_) fun h => ?_ <;> simp (config := { failIfUnchanged := false }) only [le_toNat, lt_toNat, eq_toNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h)
    | (refine bind_congr (Prod.forall.2 fun _ _ => ?_); try dsimp only)
    | (with_reducible refine bind_congr fun _ => ?_)
    | (with_reducible refine ite_congr rfl (fun _ => ?_) fun _ => ?_)
    | (split <;> simp (config := { failIfUnchanged := false }) (implicitDefEqProofs := false) (maxSteps := 2000000) only [air_parallelCounter_name, air_parallelCounter_dialect, air_parallelCounter_body, air_parallelCounter_types, air_parallelCounter_layouts, air_parallelCounter_params, air_parallelCounter_abiCalls, air_parallelCounter_ioModel, air_sem, enc_parallelCounter, policy_parallelCounter, entry_parallelCounter, frame_parallelCounter, Renumber.execFuncAt, Renumber.execFuncVAt, Renumber.selFrame, air_parallelCounter_atomic0, air_parallelCounter_init1, air_parallelCounter_sentinel19, spawn_policy, Option.toList_none, Value.items?_ofList, target_bump, source_6, callee_1, bound_1, callee_3, bound_3, callee_5, bound_5, callee_6, Cert.after_loop, Cert.after_dispatch, mapRes, id_eq, Env.val, Frame.cell, Exit.again, exitOk])
    | rfl)

theorem parallelCounter_fix (args : List Value)
    (h : argsOk air_parallelCounter air_parallelCounter.params.toList args = true) :
    execFunc program genC air_parallelCounter args = genC "threads.parallelCounter" args := by
  replace h : argsOk air_parallelCounter [0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOk (.int false 32) v0 = true := h0
  rw [valOk_int h0]
  rw [parallelCounter_step (v0.toBV 32)]
  simp only [air_sem]

theorem air_race_init0 : (initCount? air_race 6 == some (Array.size (α := _root_.Air2Lean.Val) #[(.inst 4)])) = true := rfl
theorem air_race_init1 : (initCount? air_race 6 == some (Array.size (α := _root_.Air2Lean.Val) #[(.inst 9)])) = true := rfl
theorem air_race_sentinel6 : sentinelValue? air_race 6 = none := rfl

set_option maxHeartbeats 3600000 in
/-- `threads.race`: the tree of the AIR semantics (under any call oracle) equals the generated definition's. -/
theorem race_step (call : Oracle (Zig.ConcM Threads.Tgt)) (p0 : BitVec 32) (p1 : BitVec 32) :
    execFunc program call air_race [(Value.int false 32 p0), (Value.int false 32 p1)] =
      (fun v => (Value.ofExcept (fun x => (Value.int false 32 x)) v)) <$> Threads.race p0 p1 := by
  conv => rhs; rw [Threads.race]
  simp (implicitDefEqProofs := false) (maxSteps := 2000000) only [air_race_name, air_race_dialect, air_race_body, air_race_types, air_race_layouts, air_race_params, air_race_abiCalls, air_race_ioModel, air_sem, policy_race, entry_race, frame_race, air_race_init0, air_race_init1, air_race_sentinel6, spawn_policy, Option.toList_none, Value.items?_ofList, target_writeFlag, source_7, callee_3, bound_3, callee_4, bound_4]
  all_goals repeat (first
    | with_reducible rfl
    | (refine bind_congr (Prod.forall.2 fun _ _ => ?_); try dsimp only)
    | (refine bind_congr fun _ => ?_)
    | (refine ite_congr rfl (fun _ => ?_) fun _ => ?_)
    | (split <;> simp (config := { failIfUnchanged := false }) (implicitDefEqProofs := false) (maxSteps := 2000000) only [air_race_name, air_race_dialect, air_race_body, air_race_types, air_race_layouts, air_race_params, air_race_abiCalls, air_race_ioModel, air_sem, policy_race, entry_race, frame_race, air_race_init0, air_race_init1, air_race_sentinel6, spawn_policy, Option.toList_none, Value.items?_ofList, target_writeFlag, source_7, callee_3, bound_3, callee_4, bound_4])
    | rfl)

theorem race_fix (args : List Value)
    (h : argsOk air_race air_race.params.toList args = true) :
    execFunc program genC air_race args = genC "threads.race" args := by
  replace h : argsOk air_race [0, 0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain ⟨v1, args, rfl, h1, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOk (.int false 32) v0 = true := h0
  rw [valOk_int h0]
  replace h1 : valOk (.int false 32) v1 = true := h1
  rw [valOk_int h1]
  rw [race_step genC (v0.toBV 32) (v1.toBV 32)]
  simp only [air_sem]

theorem air_swapFlag_atomic0 : atomicFor? air_swapFlag (.rmw .xchg) 7 = some (.int false 32 32) := rfl
theorem air_swapFlag_name : air_swapFlag.name = "threads.swapFlag" := rfl
theorem air_swapFlag_dialect : air_swapFlag.dialect = { version := Air2Lean.ZigVersion.v0_16_0, arch := "aarch64", os := "macos", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["aes", "aggressive_fma", "alternate_sextload_cvt_f32_pattern", "altnzcv", "am", "arith_bcc_fusion", "arith_cbz_fusion", "ccdp", "ccidx", "ccpp", "complxnum", "contextidr_el2", "crc", "disable_latency_sched_heuristic", "dit", "dotprod", "el2vmsa", "el3", "flagm", "fp16fml", "fp_armv8", "fptoint", "fullfp16", "fuse_address", "fuse_aes", "fuse_arith_logic", "fuse_crypto_eor", "fuse_csel", "fuse_literals", "jsconv", "lor", "lse", "lse2", "mpam", "neon", "nv", "pan", "pan_rwv", "pauth", "perfmon", "predres", "ras", "rcpc", "rcpc_immo", "rdm", "sb", "sel2", "sha2", "sha3", "specrestrict", "ssbs", "store_pair_suppress", "tlb_rmi", "tracev8_4", "uaops", "v8_1a", "v8_2a", "v8_3a", "v8_4a", "v8a", "vh", "zcm_fpr64", "zcm_gpr64", "zcz", "zcz_gp"], linkLibc := (some true), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_swapFlag_body : air_swapFlag.body =
  #[⟨0, 0, (.arg 0)⟩,
    ⟨10, 1, (.line 2)⟩,
    ⟨1, 4, (.fieldPtr (.inst 0) 0)⟩,
    ⟨11, 1, (.line 2)⟩,
    ⟨2, 5, (.load (.inst 1))⟩,
    ⟨12, 1, (.line 2)⟩,
    ⟨3, 6, (.fieldPtr (.inst 0) 1)⟩,
    ⟨4, 7, (.load (.inst 3))⟩,
    ⟨13, 1, (.line 2)⟩,
    ⟨5, 7, (.block #[⟨14, 1, (.dbg (some "self") (some (.inst 2)))⟩,
    ⟨15, 1, (.dbg (some "operand") (some (.inst 4)))⟩,
    ⟨16, 1, (.dbg (some "order") (some (.enumTag 8 (5 : Int))))⟩,
    ⟨17, 1, (.line 2)⟩,
    ⟨6, 6, (.fieldPtr (.inst 2) 0)⟩,
    ⟨7, 7, (.atomicRmw .xchg .seqCst (.inst 6) (.inst 4))⟩,
    ⟨18, 1, (.line 2)⟩,
    ⟨8, 10, (.br 5 (.inst 7))⟩])⟩,
    ⟨9, 10, (.ret .void)⟩] := rfl
theorem air_swapFlag_types : air_swapFlag.types = #[(.ptr "one" false 11), .void, (.ptr "one" false 0), (.ptr "one" true 0), (.ptr "one" false 5), (.ptr "one" false 12), (.ptr "one" false 7), (.int false 32), (.enum "builtin.AtomicOrder" 13 true #[("unordered", (0 : Int)), ("monotonic", (1 : Int)), ("acquire", (2 : Int)), ("release", (3 : Int)), ("acq_rel", (4 : Int)), ("seq_cst", (5 : Int))]), (.ptr "one" true 5), .noreturn, (.struct "threads.SwapCtx" "auto" #[("flag", 5), ("val", 7)]), (.struct "atomic.Value(u32)" "extern" #[("raw", 7)]), (.int false 3)] := rfl
theorem air_swapFlag_layouts : air_swapFlag.layouts = #[{ size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 16), align := (some 8), offsets := #[0, 8], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[0], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_swapFlag_params : air_swapFlag.params = #[0] := rfl
theorem air_swapFlag_abiCalls : air_swapFlag.abiCalls = #[] := (rfl)
theorem air_swapFlag_ioModel : air_swapFlag.ioModel = .std := rfl

set_option maxHeartbeats 1000000 in
/-- `threads.swapFlag`: the tree of the AIR semantics (under any call oracle) equals the generated definition's. -/
theorem swapFlag_step (call : Oracle (Zig.ConcM Threads.Tgt)) (p0 : Zig.Ptr) :
    execFunc program call air_swapFlag [(Value.ptr p0)] =
      (fun _ => Value.void) <$> Threads.swapFlag p0 := by
  conv => rhs; rw [Threads.swapFlag]
  simp (implicitDefEqProofs := false) (maxSteps := 2000000) only [air_swapFlag_name, air_swapFlag_dialect, air_swapFlag_body, air_swapFlag_types, air_swapFlag_layouts, air_swapFlag_params, air_swapFlag_abiCalls, air_swapFlag_ioModel, air_sem, policy_swapFlag, entry_swapFlag, frame_swapFlag, air_swapFlag_atomic0, source_8]

theorem swapFlag_fix (args : List Value)
    (h : argsOk air_swapFlag air_swapFlag.params.toList args = true) :
    execFunc program genC air_swapFlag args = genC "threads.swapFlag" args := by
  replace h : argsOk air_swapFlag [0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOk (.ptr "one" false 11) v0 = true := h0
  rw [valOk_ptr (hs := by decide) h0]
  rw [swapFlag_step genC v0.toPtr]
  simp only [air_sem]

theorem air_xchgRace_atomic0 : atomicFor? air_xchgRace .load 0 = some (.int false 32 32) := rfl
theorem air_xchgRace_init1 : (initCount? air_xchgRace 9 == some (Array.size (α := _root_.Air2Lean.Val) #[(.inst 5)])) = true := rfl
theorem air_xchgRace_init2 : (initCount? air_xchgRace 9 == some (Array.size (α := _root_.Air2Lean.Val) #[(.inst 10)])) = true := rfl
theorem air_xchgRace_sentinel9 : sentinelValue? air_xchgRace 9 = none := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 1584 in
/-- `threads.xchgRace`: the tree of the AIR semantics, with the generated program answering its calls, equals the generated definition's. -/
theorem xchgRace_step (p0 : BitVec 32) (p1 : BitVec 32) :
    execFunc program genC air_xchgRace [(Value.int false 32 p0), (Value.int false 32 p1)] =
      (fun v => (Value.ofExcept (fun x => (Value.int false 32 x)) v)) <$> Threads.xchgRace p0 p1 := by
  conv => rhs; rw [Threads.xchgRace]
  simp (implicitDefEqProofs := false) (maxSteps := 2000000) only [air_xchgRace_name, air_xchgRace_dialect, air_xchgRace_body, air_xchgRace_types, air_xchgRace_layouts, air_xchgRace_params, air_xchgRace_abiCalls, air_xchgRace_ioModel, air_sem, policy_xchgRace, entry_xchgRace, frame_xchgRace, air_xchgRace_atomic0, air_xchgRace_init1, air_xchgRace_init2, air_xchgRace_sentinel9, spawn_policy, Option.toList_none, Value.items?_ofList, target_swapFlag, source_10, callee_1, bound_1, callee_3, bound_3, callee_7, bound_7]
  all_goals repeat (first
    | with_reducible rfl
    | (refine bind_congr (Prod.forall.2 fun _ _ => ?_); try dsimp only)
    | (refine bind_congr fun _ => ?_)
    | (refine ite_congr rfl (fun _ => ?_) fun _ => ?_)
    | (split <;> simp (config := { failIfUnchanged := false }) (implicitDefEqProofs := false) (maxSteps := 2000000) only [air_xchgRace_name, air_xchgRace_dialect, air_xchgRace_body, air_xchgRace_types, air_xchgRace_layouts, air_xchgRace_params, air_xchgRace_abiCalls, air_xchgRace_ioModel, air_sem, policy_xchgRace, entry_xchgRace, frame_xchgRace, air_xchgRace_atomic0, air_xchgRace_init1, air_xchgRace_init2, air_xchgRace_sentinel9, spawn_policy, Option.toList_none, Value.items?_ofList, target_swapFlag, source_10, callee_1, bound_1, callee_3, bound_3, callee_7, bound_7])
    | rfl)

theorem xchgRace_fix (args : List Value)
    (h : argsOk air_xchgRace air_xchgRace.params.toList args = true) :
    execFunc program genC air_xchgRace args = genC "threads.xchgRace" args := by
  replace h : argsOk air_xchgRace [0, 0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain ⟨v1, args, rfl, h1, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOk (.int false 32) v0 = true := h0
  rw [valOk_int h0]
  replace h1 : valOk (.int false 32) v1 = true := h1
  rw [valOk_int h1]
  rw [xchgRace_step (v0.toBV 32) (v1.toBV 32)]
  simp only [air_sem]

/-- The generated program satisfies every certified concurrent function's AIR equation. -/
theorem genC_fixpoint : FixpointC program genC concTable :=
  ⟨(by intro f args hp ha; rw [lookup_bump] at hp; cases hp; exact bump_fix args ha), (by intro f args hp ha; rw [lookup_claim] at hp; cases hp; exact claim_fix args ha), (by intro f args hp ha; rw [lookup_claimOnce] at hp; cases hp; exact claimOnce_fix args ha), (by intro f args hp ha; rw [lookup_disjoint] at hp; cases hp; exact disjoint_fix args ha), (by intro f args hp ha; rw [lookup_parallelCounter] at hp; cases hp; exact parallelCounter_fix args ha), (by intro f args hp ha; rw [lookup_race] at hp; cases hp; exact race_fix args ha), (by intro f args hp ha; rw [lookup_swapFlag] at hp; cases hp; exact swapFlag_fix args ha), (by intro f args hp ha; rw [lookup_xchgRace] at hp; cases hp; exact xchgRace_fix args ha), trivial⟩

/-- Every tree of the AIR semantics of the certified names is below the generated program's: each
result, panic and stop at a sync op that it has is the generated definition's. -/
theorem runConc_le_gen : Lean.Order.PartialOrder.rel (runConc Threads.Tgt program table concTable) genC :=
  runConc_le_of_table run_le_gen genC_fixpoint (.of_answers (arms := genCArms)
    ⟨⟨_, lookup_bump⟩, ⟨_, lookup_claim⟩, ⟨_, lookup_claimOnce⟩, ⟨_, lookup_disjoint⟩, ⟨_, lookup_parallelCounter⟩, ⟨_, lookup_race⟩, ⟨_, lookup_swapFlag⟩, ⟨_, lookup_xchgRace⟩, trivial⟩
    ⟨fun h => absurd (List.mem_of_getElem? (i := 0) rfl) h,
      fun h => absurd (List.mem_of_getElem? (i := 1) rfl) h,
      fun h => absurd (List.mem_of_getElem? (i := 2) rfl) h,
      fun h => absurd (List.mem_of_getElem? (i := 3) rfl) h,
      fun h => absurd (List.mem_of_getElem? (i := 4) rfl) h,
      fun h => absurd (List.mem_of_getElem? (i := 5) rfl) h,
      fun h => absurd (List.mem_of_getElem? (i := 6) rfl) h,
      fun h => absurd (List.mem_of_getElem? (i := 7) rfl) h,
      fun _ _ => others_of_lookup lookup_atomic_Value_threads_Phase_init,
      fun _ _ => others_of_lookup lookup_atomic_Value_u32_init,
      fun _ _ => others_of_lookup lookup_writeFlag,
      trivial⟩
    fun _ _ => others_of_plain rfl (by decide +kernel))

/-- A thread spawned for `threads.claim` runs it on the captured arguments: the generated dispatcher runs
the same definition. -/
theorem dispatch_claim (c0 : Zig.Ptr) :
    runTask genC ((.claim c0) : Threads.Tgt) = Threads.dispatch (.claim c0) := by
  show (discard (genC "threads.claim" [(Value.ptr c0)]) : Zig.ConcM Threads.Tgt Unit) = _
  simp only [Threads.dispatch, Cert.discard_map, air_sem]

/-- A thread spawned for `threads.writeFlag` runs it on the captured arguments: the generated dispatcher runs
the same definition. -/
theorem dispatch_writeFlag (c0 : Zig.Ptr) :
    runTask genC ((.writeFlag c0) : Threads.Tgt) = Threads.dispatch (.writeFlag c0) := by
  show (discard (genC "threads.writeFlag" [(Value.ptr c0)]) : Zig.ConcM Threads.Tgt Unit) = _
  simp only [Threads.dispatch, Cert.discard_map, air_sem]

/-- A thread spawned for `threads.bump` runs it on the captured arguments: the generated dispatcher runs
the same definition. -/
theorem dispatch_bump (c0 : Zig.Ptr) :
    runTask genC ((.bump c0) : Threads.Tgt) = Threads.dispatch (.bump c0) := by
  show (discard (genC "threads.bump" [(Value.ptr c0)]) : Zig.ConcM Threads.Tgt Unit) = _
  simp only [Threads.dispatch, Cert.discard_map, air_sem]

/-- A thread spawned for `threads.swapFlag` runs it on the captured arguments: the generated dispatcher runs
the same definition. -/
theorem dispatch_swapFlag (c0 : Zig.Ptr) :
    runTask genC ((.swapFlag c0) : Threads.Tgt) = Threads.dispatch (.swapFlag c0) := by
  show (discard (genC "threads.swapFlag" [(Value.ptr c0)]) : Zig.ConcM Threads.Tgt Unit) = _
  simp only [Threads.dispatch, Cert.discard_map, air_sem]

theorem dispatch_le (t : Threads.Tgt) : Lean.Order.PartialOrder.rel (runTask genC t) (Threads.dispatch t) := by
  match t with
  | (.claim c0) => exact rel_of_eq (dispatch_claim c0)
  | (.writeFlag c0) => exact rel_of_eq (dispatch_writeFlag c0)
  | (.bump c0) => exact rel_of_eq (dispatch_bump c0)
  | (.swapFlag c0) => exact rel_of_eq (dispatch_swapFlag c0)

/-- No global is `threadlocal`: a child starts with its function. -/
theorem tls_none : tlsOf program = [] := rfl

/-- Whole runs, children included: each run of the AIR semantics of the certified functions that has a
result, with every child run by the semantics too, has that result in the generated program. -/
theorem whole_sound (env : Zig.Env) (fuel : Nat) (o : Nat → Nat) (m₀ : Zig.Mem) (name : String)
    (args : List Value) {r : Except Zig.Error (Value × Zig.Mem)}
    (h : (Zig.Sched.run env (Sem.dispatch program table concTable) fuel o
      (runConc Threads.Tgt program table concTable name args) m₀).run = some r) :
    (Zig.Sched.run env Threads.dispatch fuel o (genC name args) m₀).run = some r :=
  program_le runConc_le_gen (fun t => by rw [tls_none]; exact dispatch_le t) env fuel o m₀ name args h

/-- `threads.bump` makes no certified call: its AIR semantics equals the generated definition. -/
theorem bump_run (p0 : Zig.Ptr) :
    runConc Threads.Tgt program table concTable "threads.bump" [(Value.ptr p0)] =
      (fun _ => Value.void) <$> Threads.bump p0 := by
  rw [runConc_of_lookup (by decide) lookup_bump]
  exact bump_step _ p0

/-- `threads.claim` makes no certified call: its AIR semantics equals the generated definition. -/
theorem claim_run (p0 : Zig.Ptr) :
    runConc Threads.Tgt program table concTable "threads.claim" [(Value.ptr p0)] =
      (fun _ => Value.void) <$> Threads.claim p0 := by
  rw [runConc_of_lookup (by decide) lookup_claim]
  exact claim_step _ p0

/-- `threads.claimOnce`: every behaviour of its AIR run is the generated definition's. -/
theorem claimOnce_sound  :
    Lean.Order.PartialOrder.rel (runConc Threads.Tgt program table concTable "threads.claimOnce" [])
      ((fun v => (Value.ofExcept (fun x => (Value.int false 32 x)) v)) <$> Threads.claimOnce ) := by
  have h := runConc_le_gen "threads.claimOnce" []
  simp only [air_sem] at h
  exact h

/-- `threads.disjoint` makes no certified call: its AIR semantics equals the generated definition. -/
theorem disjoint_run (p0 : BitVec 32) (p1 : BitVec 32) :
    runConc Threads.Tgt program table concTable "threads.disjoint" [(Value.int false 32 p0), (Value.int false 32 p1)] =
      (fun v => (Value.ofExcept (fun x => (Value.int false 32 x)) v)) <$> Threads.disjoint p0 p1 := by
  rw [runConc_of_lookup (by decide) lookup_disjoint]
  exact disjoint_step _ p0 p1

/-- `threads.parallelCounter`: every behaviour of its AIR run is the generated definition's. -/
theorem parallelCounter_sound (p0 : BitVec 32) :
    Lean.Order.PartialOrder.rel (runConc Threads.Tgt program table concTable "threads.parallelCounter" [(Value.int false 32 p0)])
      ((fun v => (Value.ofExcept (fun x => (Value.int false 32 x)) v)) <$> Threads.parallelCounter p0) := by
  have h := runConc_le_gen "threads.parallelCounter" [(Value.int false 32 p0)]
  simp only [air_sem] at h
  exact h

/-- `threads.race` makes no certified call: its AIR semantics equals the generated definition. -/
theorem race_run (p0 : BitVec 32) (p1 : BitVec 32) :
    runConc Threads.Tgt program table concTable "threads.race" [(Value.int false 32 p0), (Value.int false 32 p1)] =
      (fun v => (Value.ofExcept (fun x => (Value.int false 32 x)) v)) <$> Threads.race p0 p1 := by
  rw [runConc_of_lookup (by decide) lookup_race]
  exact race_step _ p0 p1

/-- `threads.swapFlag` makes no certified call: its AIR semantics equals the generated definition. -/
theorem swapFlag_run (p0 : Zig.Ptr) :
    runConc Threads.Tgt program table concTable "threads.swapFlag" [(Value.ptr p0)] =
      (fun _ => Value.void) <$> Threads.swapFlag p0 := by
  rw [runConc_of_lookup (by decide) lookup_swapFlag]
  exact swapFlag_step _ p0

/-- `threads.xchgRace`: every behaviour of its AIR run is the generated definition's. -/
theorem xchgRace_sound (p0 : BitVec 32) (p1 : BitVec 32) :
    Lean.Order.PartialOrder.rel (runConc Threads.Tgt program table concTable "threads.xchgRace" [(Value.int false 32 p0), (Value.int false 32 p1)])
      ((fun v => (Value.ofExcept (fun x => (Value.int false 32 x)) v)) <$> Threads.xchgRace p0 p1) := by
  have h := runConc_le_gen "threads.xchgRace" [(Value.int false 32 p0), (Value.int false 32 p1)]
  simp only [air_sem] at h
  exact h

/-! ## The exported functions

`<f>_raw` is the theorem of `<f>` about the function before every Canon rewrite. By function:

* `atomic.Value(threads.Phase).init` raw: an equality
* `atomic.Value(u32).init` raw: an equality
* `threads.bump` raw: `⊑`
* `threads.claim` raw: `⊑`
* `threads.claimOnce` raw: `⊑`
* `threads.disjoint` raw: `⊑`
* `threads.parallelCounter` raw: `≼`, up to illegal behaviour before
* `threads.race` raw: `⊑`
* `threads.swapFlag` raw: `⊑`
* `threads.writeFlag` raw: `⊑`
* `threads.xchgRace` raw: `⊑`
-/

/-- `atomic.Value(threads.Phase).init` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_0 : Func :=
  { source_0 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 2, (.line 2)⟩,
    ⟨2, 3, .alloc⟩,
    ⟨3, 4, (.fieldPtr (.inst 2) 0)⟩,
    ⟨4, 2, (.store (.inst 3) (.inst 0))⟩,
    ⟨5, 2, (.line 2)⟩,
    ⟨6, 5, (.retLoad (.inst 2))⟩] }

/-- `atomic.Value(u32).init` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_1 : Func :=
  { source_1 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 2, (.line 2)⟩,
    ⟨2, 3, .alloc⟩,
    ⟨3, 4, (.fieldPtr (.inst 2) 0)⟩,
    ⟨4, 2, (.store (.inst 3) (.inst 0))⟩,
    ⟨5, 2, (.line 2)⟩,
    ⟨6, 5, (.retLoad (.inst 2))⟩] }

/-- `threads.bump` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_2 : Func :=
  { source_2 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 2, .alloc⟩,
    ⟨2, 1, (.store (.inst 1) (.inst 0))⟩,
    ⟨3, 3, (.bitcast false (.inst 1))⟩,
    ⟨4, 1, (.line 2)⟩,
    ⟨5, 4, .alloc⟩,
    ⟨6, 1, (.store (.inst 5) (.int 5 (0 : Int)))⟩,
    ⟨7, 1, (.dbg (some "i") (some (.inst 5)))⟩,
    ⟨8, 1, (.block #[⟨9, 6, (.loop #[⟨10, 1, (.block #[⟨11, 1, (.line 3)⟩,
    ⟨12, 5, (.load (.inst 5))⟩,
    ⟨13, 1, (.line 3)⟩,
    ⟨14, 0, (.load (.inst 3))⟩,
    ⟨15, 4, (.fieldPtr (.inst 14) 1)⟩,
    ⟨16, 5, (.load (.inst 15))⟩,
    ⟨17, 7, (.cmp .lt (.inst 12) (.inst 16))⟩,
    ⟨48, 6, (.condBr (.inst 17) #[⟨19, 1, (.line 4)⟩,
    ⟨20, 0, (.load (.inst 3))⟩,
    ⟨21, 8, (.fieldPtr (.inst 20) 0)⟩,
    ⟨22, 1, (.line 4)⟩,
    ⟨23, 9, (.load (.inst 21))⟩,
    ⟨24, 1, (.line 4)⟩,
    ⟨25, 5, (.block #[⟨26, 1, (.dbg (some "self") (some (.inst 23)))⟩,
    ⟨27, 1, (.dbg (some "operand") (some (.int 5 (1 : Int))))⟩,
    ⟨28, 1, (.dbg (some "order") (some (.enumTag 10 (5 : Int))))⟩,
    ⟨29, 8, .alloc⟩,
    ⟨30, 1, (.store (.inst 29) (.inst 23))⟩,
    ⟨31, 11, (.bitcast false (.inst 29))⟩,
    ⟨32, 1, (.line 2)⟩,
    ⟨33, 9, (.load (.inst 31))⟩,
    ⟨34, 4, (.fieldPtr (.inst 33) 0)⟩,
    ⟨35, 5, (.atomicRmw .add .seqCst (.inst 34) (.int 5 (1 : Int)))⟩,
    ⟨36, 1, (.line 2)⟩,
    ⟨37, 6, (.br 25 (.inst 35))⟩])⟩,
    ⟨38, 1, (.line 5)⟩,
    ⟨39, 1, (.dbg none none)⟩,
    ⟨41, 1, (.line 3)⟩,
    ⟨42, 5, (.load (.inst 5))⟩,
    ⟨43, 1, (.line 3)⟩,
    ⟨44, 5, (.arith .add .checked (.inst 42) (.int 5 (1 : Int)))⟩,
    ⟨45, 1, (.store (.inst 5) (.inst 44))⟩,
    ⟨46, 6, (.br 10 .void)⟩] #[⟨47, 6, (.br 8 .void)⟩])⟩])⟩,
    ⟨49, 6, (.repeat 9)⟩])⟩])⟩,
    ⟨50, 6, (.ret .void)⟩] }

/-- `threads.claim` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_3 : Func :=
  { source_3 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 2, .alloc⟩,
    ⟨2, 1, (.store (.inst 1) (.inst 0))⟩,
    ⟨3, 3, (.bitcast false (.inst 1))⟩,
    ⟨4, 1, (.line 2)⟩,
    ⟨5, 1, (.block #[⟨6, 1, (.line 2)⟩,
    ⟨7, 0, (.load (.inst 3))⟩,
    ⟨8, 4, (.fieldPtr (.inst 7) 0)⟩,
    ⟨9, 1, (.line 2)⟩,
    ⟨10, 5, (.load (.inst 8))⟩,
    ⟨11, 1, (.line 2)⟩,
    ⟨12, 6, (.block #[⟨13, 1, (.dbg (some "self") (some (.inst 10)))⟩,
    ⟨14, 1, (.dbg (some "expected_value") (some (.enumTag 7 (0 : Int))))⟩,
    ⟨15, 1, (.dbg (some "new_value") (some (.enumTag 7 (1 : Int))))⟩,
    ⟨16, 1, (.dbg (some "success_order") (some (.enumTag 8 (4 : Int))))⟩,
    ⟨17, 1, (.dbg (some "fail_order") (some (.enumTag 8 (2 : Int))))⟩,
    ⟨18, 4, .alloc⟩,
    ⟨19, 1, (.store (.inst 18) (.inst 10))⟩,
    ⟨20, 9, (.bitcast false (.inst 18))⟩,
    ⟨21, 1, (.line 8)⟩,
    ⟨22, 5, (.load (.inst 20))⟩,
    ⟨23, 10, (.fieldPtr (.inst 22) 0)⟩,
    ⟨24, 6, (.cmpxchg false (.inst 23) (.enumTag 7 (0 : Int)) (.enumTag 7 (1 : Int)) .acqRel .acquire)⟩,
    ⟨25, 1, (.line 8)⟩,
    ⟨26, 11, (.br 12 (.inst 24))⟩])⟩,
    ⟨27, 12, (.isNull (.inst 12))⟩,
    ⟨49, 11, (.condBr (.inst 27) #[⟨28, 1, (.line 3)⟩,
    ⟨29, 0, (.load (.inst 3))⟩,
    ⟨30, 13, (.fieldPtr (.inst 29) 1)⟩,
    ⟨31, 1, (.line 3)⟩,
    ⟨32, 14, (.load (.inst 30))⟩,
    ⟨33, 1, (.line 3)⟩,
    ⟨34, 15, (.block #[⟨35, 1, (.dbg (some "self") (some (.inst 32)))⟩,
    ⟨36, 1, (.dbg (some "operand") (some (.int 15 (1 : Int))))⟩,
    ⟨37, 1, (.dbg (some "order") (some (.enumTag 8 (1 : Int))))⟩,
    ⟨38, 13, .alloc⟩,
    ⟨39, 1, (.store (.inst 38) (.inst 32))⟩,
    ⟨40, 16, (.bitcast false (.inst 38))⟩,
    ⟨41, 1, (.line 2)⟩,
    ⟨42, 14, (.load (.inst 40))⟩,
    ⟨43, 17, (.fieldPtr (.inst 42) 0)⟩,
    ⟨44, 15, (.atomicRmw .add .monotonic (.inst 43) (.int 15 (1 : Int)))⟩,
    ⟨45, 1, (.line 2)⟩,
    ⟨46, 11, (.br 34 (.inst 44))⟩])⟩,
    ⟨47, 11, (.br 5 .void)⟩] #[⟨48, 11, (.br 5 .void)⟩])⟩])⟩,
    ⟨50, 11, (.ret .void)⟩] }

/-- `threads.claimOnce` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_4 : Func :=
  { source_4 with body :=
    #[⟨0, 1, (.line 2)⟩,
    ⟨1, 2, .alloc⟩,
    ⟨2, 1, (.line 2)⟩,
    ⟨4, 3, (.call (.func "atomic.Value(threads.Phase).init" false none) #[(.enumTag 5 (0 : Int))])⟩,
    ⟨5, 1, (.store (.inst 1) (.inst 4))⟩,
    ⟨7, 1, (.dbg (some "phase") (some (.inst 1)))⟩,
    ⟨8, 1, (.line 3)⟩,
    ⟨9, 6, .alloc⟩,
    ⟨10, 1, (.line 3)⟩,
    ⟨11, 7, (.call (.func "atomic.Value(u32).init" false none) #[(.int 9 (0 : Int))])⟩,
    ⟨12, 1, (.store (.inst 9) (.inst 11))⟩,
    ⟨14, 1, (.dbg (some "wins") (some (.inst 9)))⟩,
    ⟨15, 1, (.line 4)⟩,
    ⟨16, 10, .alloc⟩,
    ⟨17, 11, (.fieldPtr (.inst 16) 0)⟩,
    ⟨18, 1, (.store (.inst 17) (.inst 1))⟩,
    ⟨19, 12, (.fieldPtr (.inst 16) 1)⟩,
    ⟨20, 1, (.store (.inst 19) (.inst 9))⟩,
    ⟨21, 1, (.dbg (some "ctx") (some (.inst 16)))⟩,
    ⟨22, 1, (.line 5)⟩,
    ⟨24, 13, (.aggregateInit #[(.inst 16)])⟩,
    ⟨26, 1, (.line 5)⟩,
    ⟨27, 14, (.call (.func "Thread.spawn__anon_2fe511292441" false (some "threads.claim")) #[(.agg 16 #[(.int 17 (16777216 : Int)), (.optNull 18)]), (.inst 24)])⟩,
    ⟨33, 19, (.try (.inst 27) #[⟨28, 20, (.errCode (.inst 27))⟩,
    ⟨29, 1, (.line 5)⟩,
    ⟨30, 21, (.bitcast false (.inst 28))⟩,
    ⟨31, 0, (.wrapErr (.inst 30))⟩,
    ⟨32, 22, (.ret (.inst 31))⟩])⟩,
    ⟨34, 23, .alloc⟩,
    ⟨35, 1, (.store (.inst 34) (.inst 33))⟩,
    ⟨36, 24, (.bitcast false (.inst 34))⟩,
    ⟨37, 1, (.dbg (some "h1") (some (.inst 33)))⟩,
    ⟨38, 1, (.line 7)⟩,
    ⟨40, 13, (.aggregateInit #[(.inst 16)])⟩,
    ⟨42, 1, (.line 7)⟩,
    ⟨43, 14, (.call (.func "Thread.spawn__anon_2fe511292441" false (some "threads.claim")) #[(.agg 16 #[(.int 17 (16777216 : Int)), (.optNull 18)]), (.inst 40)])⟩,
    ⟨53, 19, (.try (.inst 43) #[⟨44, 20, (.errCode (.inst 43))⟩,
    ⟨45, 1, (.line 6)⟩,
    ⟨46, 19, (.load (.inst 36))⟩,
    ⟨47, 1, (.line 6)⟩,
    ⟨48, 1, (.call (.func "Thread.join" false none) #[(.inst 46)])⟩,
    ⟨49, 1, (.line 7)⟩,
    ⟨50, 21, (.bitcast false (.inst 44))⟩,
    ⟨51, 0, (.wrapErr (.inst 50))⟩,
    ⟨52, 22, (.ret (.inst 51))⟩])⟩,
    ⟨54, 23, .alloc⟩,
    ⟨55, 1, (.store (.inst 54) (.inst 53))⟩,
    ⟨56, 24, (.bitcast false (.inst 54))⟩,
    ⟨57, 1, (.dbg (some "h2") (some (.inst 53)))⟩,
    ⟨58, 1, (.line 8)⟩,
    ⟨59, 19, (.load (.inst 36))⟩,
    ⟨60, 1, (.line 8)⟩,
    ⟨61, 1, (.call (.func "Thread.join" false none) #[(.inst 59)])⟩,
    ⟨62, 1, (.line 9)⟩,
    ⟨63, 19, (.load (.inst 56))⟩,
    ⟨64, 1, (.line 9)⟩,
    ⟨65, 1, (.call (.func "Thread.join" false none) #[(.inst 63)])⟩,
    ⟨66, 1, (.line 10)⟩,
    ⟨67, 26, (.bitcast false (.inst 9))⟩,
    ⟨68, 1, (.line 10)⟩,
    ⟨69, 9, (.block #[⟨70, 1, (.dbg (some "self") (some (.inst 67)))⟩,
    ⟨71, 1, (.dbg (some "order") (some (.enumTag 27 (5 : Int))))⟩,
    ⟨72, 28, .alloc⟩,
    ⟨73, 1, (.store (.inst 72) (.inst 67))⟩,
    ⟨74, 29, (.bitcast false (.inst 72))⟩,
    ⟨75, 1, (.line 2)⟩,
    ⟨76, 26, (.load (.inst 74))⟩,
    ⟨77, 30, (.fieldPtr (.inst 76) 0)⟩,
    ⟨78, 9, (.atomicLoad (.inst 77) .seqCst)⟩,
    ⟨79, 1, (.line 2)⟩,
    ⟨80, 22, (.br 69 (.inst 78))⟩])⟩,
    ⟨81, 1, (.line 10)⟩,
    ⟨82, 31, (.bitcast false (.inst 1))⟩,
    ⟨83, 1, (.line 10)⟩,
    ⟨84, 5, (.block #[⟨85, 1, (.dbg (some "self") (some (.inst 82)))⟩,
    ⟨86, 1, (.dbg (some "order") (some (.enumTag 27 (5 : Int))))⟩,
    ⟨87, 32, .alloc⟩,
    ⟨88, 1, (.store (.inst 87) (.inst 82))⟩,
    ⟨89, 33, (.bitcast false (.inst 87))⟩,
    ⟨90, 1, (.line 2)⟩,
    ⟨91, 31, (.load (.inst 89))⟩,
    ⟨92, 34, (.fieldPtr (.inst 91) 0)⟩,
    ⟨93, 5, (.atomicLoad (.inst 92) .seqCst)⟩,
    ⟨94, 1, (.line 2)⟩,
    ⟨95, 22, (.br 84 (.inst 93))⟩])⟩,
    ⟨96, 9, (.bitcast false (.inst 84))⟩,
    ⟨97, 1, (.line 10)⟩,
    ⟨98, 9, (.arith .add .checked (.inst 69) (.inst 96))⟩,
    ⟨99, 1, (.line 10)⟩,
    ⟨100, 0, (.wrapErrPayload (.inst 98))⟩,
    ⟨101, 22, (.ret (.inst 100))⟩] }

/-- `threads.disjoint` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_5 : Func :=
  { source_5 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 0, (.arg 1)⟩,
    ⟨2, 2, (.line 2)⟩,
    ⟨3, 3, .alloc⟩,
    ⟨4, 2, (.store (.inst 3) (.int 0 (0 : Int)))⟩,
    ⟨5, 2, (.dbg (some "x") (some (.inst 3)))⟩,
    ⟨6, 2, (.line 3)⟩,
    ⟨7, 3, .alloc⟩,
    ⟨8, 2, (.store (.inst 7) (.int 0 (0 : Int)))⟩,
    ⟨9, 2, (.dbg (some "y") (some (.inst 7)))⟩,
    ⟨10, 2, (.line 4)⟩,
    ⟨11, 4, .alloc⟩,
    ⟨12, 5, (.fieldPtr (.inst 11) 0)⟩,
    ⟨13, 2, (.store (.inst 12) (.inst 3))⟩,
    ⟨14, 3, (.fieldPtr (.inst 11) 1)⟩,
    ⟨15, 2, (.store (.inst 14) (.inst 0))⟩,
    ⟨16, 2, (.dbg (some "c1") (some (.inst 11)))⟩,
    ⟨17, 2, (.line 5)⟩,
    ⟨18, 4, .alloc⟩,
    ⟨19, 5, (.fieldPtr (.inst 18) 0)⟩,
    ⟨20, 2, (.store (.inst 19) (.inst 7))⟩,
    ⟨21, 3, (.fieldPtr (.inst 18) 1)⟩,
    ⟨22, 2, (.store (.inst 21) (.inst 1))⟩,
    ⟨23, 2, (.dbg (some "c2") (some (.inst 18)))⟩,
    ⟨24, 2, (.line 6)⟩,
    ⟨26, 6, (.aggregateInit #[(.inst 11)])⟩,
    ⟨28, 2, (.line 6)⟩,
    ⟨29, 7, (.call (.func "Thread.spawn__anon_38b097f79758" false (some "threads.writeFlag")) #[(.agg 9 #[(.int 10 (16777216 : Int)), (.optNull 11)]), (.inst 26)])⟩,
    ⟨35, 12, (.try (.inst 29) #[⟨30, 13, (.errCode (.inst 29))⟩,
    ⟨31, 2, (.line 6)⟩,
    ⟨32, 14, (.bitcast false (.inst 30))⟩,
    ⟨33, 1, (.wrapErr (.inst 32))⟩,
    ⟨34, 15, (.ret (.inst 33))⟩])⟩,
    ⟨36, 16, .alloc⟩,
    ⟨37, 2, (.store (.inst 36) (.inst 35))⟩,
    ⟨38, 17, (.bitcast false (.inst 36))⟩,
    ⟨39, 2, (.dbg (some "h1") (some (.inst 35)))⟩,
    ⟨40, 2, (.line 8)⟩,
    ⟨42, 6, (.aggregateInit #[(.inst 18)])⟩,
    ⟨44, 2, (.line 8)⟩,
    ⟨45, 7, (.call (.func "Thread.spawn__anon_38b097f79758" false (some "threads.writeFlag")) #[(.agg 9 #[(.int 10 (16777216 : Int)), (.optNull 11)]), (.inst 42)])⟩,
    ⟨55, 12, (.try (.inst 45) #[⟨46, 13, (.errCode (.inst 45))⟩,
    ⟨47, 2, (.line 7)⟩,
    ⟨48, 12, (.load (.inst 38))⟩,
    ⟨49, 2, (.line 7)⟩,
    ⟨50, 2, (.call (.func "Thread.join" false none) #[(.inst 48)])⟩,
    ⟨51, 2, (.line 8)⟩,
    ⟨52, 14, (.bitcast false (.inst 46))⟩,
    ⟨53, 1, (.wrapErr (.inst 52))⟩,
    ⟨54, 15, (.ret (.inst 53))⟩])⟩,
    ⟨56, 16, .alloc⟩,
    ⟨57, 2, (.store (.inst 56) (.inst 55))⟩,
    ⟨58, 17, (.bitcast false (.inst 56))⟩,
    ⟨59, 2, (.dbg (some "h2") (some (.inst 55)))⟩,
    ⟨60, 2, (.line 9)⟩,
    ⟨61, 12, (.load (.inst 38))⟩,
    ⟨62, 2, (.line 9)⟩,
    ⟨63, 2, (.call (.func "Thread.join" false none) #[(.inst 61)])⟩,
    ⟨64, 2, (.line 10)⟩,
    ⟨65, 12, (.load (.inst 58))⟩,
    ⟨66, 2, (.line 10)⟩,
    ⟨67, 2, (.call (.func "Thread.join" false none) #[(.inst 65)])⟩,
    ⟨68, 2, (.line 11)⟩,
    ⟨69, 0, (.load (.inst 3))⟩,
    ⟨70, 0, (.load (.inst 7))⟩,
    ⟨71, 0, (.arith .add .wrap (.inst 69) (.inst 70))⟩,
    ⟨72, 2, (.line 11)⟩,
    ⟨73, 1, (.wrapErrPayload (.inst 71))⟩,
    ⟨74, 15, (.ret (.inst 73))⟩] }

/-- `threads.parallelCounter` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_6 : Func :=
  { source_6 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 2, (.line 2)⟩,
    ⟨2, 3, .alloc⟩,
    ⟨3, 2, (.line 2)⟩,
    ⟨5, 4, (.call (.func "atomic.Value(u32).init" false none) #[(.int 0 (0 : Int))])⟩,
    ⟨6, 2, (.store (.inst 2) (.inst 5))⟩,
    ⟨8, 2, (.dbg (some "counter") (some (.inst 2)))⟩,
    ⟨9, 2, (.line 3)⟩,
    ⟨10, 6, .alloc⟩,
    ⟨11, 2, (.store (.inst 10) (.undef 7))⟩,
    ⟨12, 2, (.dbg (some "ctxs") (some (.inst 10)))⟩,
    ⟨13, 8, .alloc⟩,
    ⟨14, 2, (.store (.inst 13) (.int 9 (0 : Int)))⟩,
    ⟨15, 2, (.line 4)⟩,
    ⟨16, 2, (.block #[⟨17, 10, (.loop #[⟨18, 9, (.load (.inst 13))⟩,
    ⟨19, 2, (.block #[⟨20, 11, (.bitcast false (.inst 18))⟩,
    ⟨21, 12, (.cmp .lt (.inst 20) (.int 11 (4 : Int)))⟩,
    ⟨33, 10, (.condBr (.inst 21) #[⟨22, 13, (.elemPtr (.inst 10) (.inst 18))⟩,
    ⟨23, 2, (.dbg (some "c") (some (.inst 22)))⟩,
    ⟨24, 2, (.line 4)⟩,
    ⟨25, 14, (.fieldPtr (.inst 22) 0)⟩,
    ⟨26, 2, (.store (.inst 25) (.inst 2))⟩,
    ⟨27, 15, (.fieldPtr (.inst 22) 1)⟩,
    ⟨28, 2, (.store (.inst 27) (.inst 0))⟩,
    ⟨29, 2, (.line 4)⟩,
    ⟨30, 2, (.dbg none none)⟩,
    ⟨31, 10, (.br 19 .void)⟩] #[⟨32, 10, (.br 16 .void)⟩])⟩])⟩,
    ⟨34, 9, (.arith .add .unchecked (.inst 18) (.int 9 (1 : Int)))⟩,
    ⟨35, 2, (.store (.inst 13) (.inst 34))⟩,
    ⟨36, 10, (.repeat 17)⟩])⟩])⟩,
    ⟨37, 2, (.line 5)⟩,
    ⟨38, 16, .alloc⟩,
    ⟨39, 2, (.store (.inst 38) (.undef 17))⟩,
    ⟨40, 2, (.dbg (some "handles") (some (.inst 38)))⟩,
    ⟨41, 2, (.line 6)⟩,
    ⟨42, 8, .alloc⟩,
    ⟨43, 2, (.store (.inst 42) (.int 9 (0 : Int)))⟩,
    ⟨44, 2, (.dbg (some "started") (some (.inst 42)))⟩,
    ⟨45, 8, .alloc⟩,
    ⟨46, 2, (.store (.inst 45) (.int 9 (0 : Int)))⟩,
    ⟨47, 2, (.line 8)⟩,
    ⟨48, 2, (.block #[⟨49, 10, (.loop #[⟨50, 9, (.load (.inst 45))⟩,
    ⟨51, 2, (.block #[⟨52, 11, (.bitcast false (.inst 50))⟩,
    ⟨53, 12, (.cmp .lt (.inst 52) (.int 11 (4 : Int)))⟩,
    ⟨121, 10, (.condBr (.inst 53) #[⟨54, 18, (.elemPtr (.inst 38) (.inst 50))⟩,
    ⟨55, 2, (.dbg (some "h") (some (.inst 54)))⟩,
    ⟨56, 13, (.elemPtr (.inst 10) (.inst 50))⟩,
    ⟨57, 2, (.dbg (some "c") (some (.inst 56)))⟩,
    ⟨58, 2, (.line 9)⟩,
    ⟨60, 19, (.aggregateInit #[(.inst 56)])⟩,
    ⟨62, 2, (.line 9)⟩,
    ⟨63, 20, (.call (.func "Thread.spawn__anon_0e83ec0d980d" false (some "threads.bump")) #[(.agg 22 #[(.int 9 (16777216 : Int)), (.optNull 23)]), (.inst 60)])⟩,
    ⟨110, 24, (.try (.inst 63) #[⟨64, 25, (.errCode (.inst 63))⟩,
    ⟨65, 2, (.line 7)⟩,
    ⟨66, 8, .alloc⟩,
    ⟨67, 2, (.store (.inst 66) (.int 9 (0 : Int)))⟩,
    ⟨68, 2, (.line 7)⟩,
    ⟨69, 9, (.load (.inst 42))⟩,
    ⟨70, 2, (.line 7)⟩,
    ⟨71, 26, (.bitcast false (.inst 38))⟩,
    ⟨72, 26, (.ptrAdd false (.inst 71) (.int 9 (0 : Int)))⟩,
    ⟨73, 9, (.arith .sub .unchecked (.inst 69) (.int 9 (0 : Int)))⟩,
    ⟨74, 12, (.cmp .le (.inst 69) (.int 9 (4 : Int)))⟩,
    ⟨77, 2, (.block #[⟨78, 10, (.condBr (.inst 74) #[⟨79, 10, (.br 77 .void)⟩] #[⟨75, 10, (.call (.func "debug.FullPanic((function 'defaultPanic')).outOfBounds" true none) #[(.inst 69), (.int 9 (4 : Int))])⟩,
    ⟨76, 10, .unreach⟩])⟩])⟩,
    ⟨80, 28, (.slice (.inst 72) (.inst 73))⟩,
    ⟨81, 9, (.sliceLen (.inst 80))⟩,
    ⟨82, 2, (.block #[⟨83, 10, (.loop #[⟨84, 9, (.load (.inst 66))⟩,
    ⟨85, 2, (.block #[⟨86, 11, (.bitcast false (.inst 84))⟩,
    ⟨87, 11, (.bitcast false (.inst 81))⟩,
    ⟨88, 12, (.cmp .lt (.inst 86) (.inst 87))⟩,
    ⟨102, 10, (.condBr (.inst 88) #[⟨89, 24, (.sliceElemVal (.inst 80) (.inst 84))⟩,
    ⟨90, 18, .alloc⟩,
    ⟨91, 2, (.store (.inst 90) (.inst 89))⟩,
    ⟨92, 29, (.bitcast false (.inst 90))⟩,
    ⟨93, 2, (.dbg (some "h") (some (.inst 89)))⟩,
    ⟨94, 2, (.line 7)⟩,
    ⟨95, 24, (.load (.inst 92))⟩,
    ⟨96, 2, (.line 7)⟩,
    ⟨97, 2, (.call (.func "Thread.join" false none) #[(.inst 95)])⟩,
    ⟨98, 2, (.line 7)⟩,
    ⟨99, 2, (.dbg none none)⟩,
    ⟨100, 10, (.br 85 .void)⟩] #[⟨101, 10, (.br 82 .void)⟩])⟩])⟩,
    ⟨103, 9, (.arith .add .unchecked (.inst 84) (.int 9 (1 : Int)))⟩,
    ⟨104, 2, (.store (.inst 66) (.inst 103))⟩,
    ⟨105, 10, (.repeat 83)⟩])⟩])⟩,
    ⟨106, 2, (.line 9)⟩,
    ⟨107, 31, (.bitcast false (.inst 64))⟩,
    ⟨108, 1, (.wrapErr (.inst 107))⟩,
    ⟨109, 10, (.ret (.inst 108))⟩])⟩,
    ⟨111, 2, (.store (.inst 54) (.inst 110))⟩,
    ⟨112, 2, (.line 10)⟩,
    ⟨113, 9, (.load (.inst 42))⟩,
    ⟨114, 2, (.line 10)⟩,
    ⟨115, 9, (.arith .add .checked (.inst 113) (.int 9 (1 : Int)))⟩,
    ⟨116, 2, (.store (.inst 42) (.inst 115))⟩,
    ⟨117, 2, (.line 11)⟩,
    ⟨118, 2, (.dbg none none)⟩,
    ⟨119, 10, (.br 51 .void)⟩] #[⟨120, 10, (.br 48 .void)⟩])⟩])⟩,
    ⟨122, 9, (.arith .add .unchecked (.inst 50) (.int 9 (1 : Int)))⟩,
    ⟨123, 2, (.store (.inst 45) (.inst 122))⟩,
    ⟨124, 10, (.repeat 49)⟩])⟩])⟩,
    ⟨125, 8, .alloc⟩,
    ⟨126, 2, (.store (.inst 125) (.int 9 (0 : Int)))⟩,
    ⟨127, 2, (.line 12)⟩,
    ⟨128, 2, (.block #[⟨129, 10, (.loop #[⟨130, 9, (.load (.inst 125))⟩,
    ⟨131, 2, (.block #[⟨132, 11, (.bitcast false (.inst 130))⟩,
    ⟨133, 12, (.cmp .lt (.inst 132) (.int 11 (4 : Int)))⟩,
    ⟨148, 10, (.condBr (.inst 133) #[⟨134, 18, (.elemPtr (.inst 38) (.inst 130))⟩,
    ⟨135, 32, .alloc⟩,
    ⟨136, 2, (.store (.inst 135) (.inst 134))⟩,
    ⟨137, 33, (.bitcast false (.inst 135))⟩,
    ⟨138, 2, (.dbg (some "h") (some (.inst 134)))⟩,
    ⟨139, 2, (.line 12)⟩,
    ⟨140, 18, (.load (.inst 137))⟩,
    ⟨141, 24, (.load (.inst 140))⟩,
    ⟨142, 2, (.line 12)⟩,
    ⟨143, 2, (.call (.func "Thread.join" false none) #[(.inst 141)])⟩,
    ⟨144, 2, (.line 12)⟩,
    ⟨145, 2, (.dbg none none)⟩,
    ⟨146, 10, (.br 131 .void)⟩] #[⟨147, 10, (.br 128 .void)⟩])⟩])⟩,
    ⟨149, 9, (.arith .add .unchecked (.inst 130) (.int 9 (1 : Int)))⟩,
    ⟨150, 2, (.store (.inst 125) (.inst 149))⟩,
    ⟨151, 10, (.repeat 129)⟩])⟩])⟩,
    ⟨152, 2, (.line 13)⟩,
    ⟨153, 34, (.bitcast false (.inst 2))⟩,
    ⟨154, 2, (.line 13)⟩,
    ⟨155, 0, (.block #[⟨156, 2, (.dbg (some "self") (some (.inst 153)))⟩,
    ⟨157, 2, (.dbg (some "order") (some (.enumTag 35 (5 : Int))))⟩,
    ⟨158, 36, .alloc⟩,
    ⟨159, 2, (.store (.inst 158) (.inst 153))⟩,
    ⟨160, 37, (.bitcast false (.inst 158))⟩,
    ⟨161, 2, (.line 2)⟩,
    ⟨162, 34, (.load (.inst 160))⟩,
    ⟨163, 38, (.fieldPtr (.inst 162) 0)⟩,
    ⟨164, 0, (.atomicLoad (.inst 163) .seqCst)⟩,
    ⟨165, 2, (.line 2)⟩,
    ⟨166, 10, (.br 155 (.inst 164))⟩])⟩,
    ⟨167, 2, (.line 13)⟩,
    ⟨168, 1, (.wrapErrPayload (.inst 155))⟩,
    ⟨169, 10, (.ret (.inst 168))⟩] }

/-- `threads.race` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_7 : Func :=
  { source_7 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 0, (.arg 1)⟩,
    ⟨2, 2, (.line 2)⟩,
    ⟨3, 3, .alloc⟩,
    ⟨4, 2, (.store (.inst 3) (.int 0 (0 : Int)))⟩,
    ⟨5, 2, (.dbg (some "flag") (some (.inst 3)))⟩,
    ⟨6, 2, (.line 3)⟩,
    ⟨7, 4, .alloc⟩,
    ⟨8, 5, (.fieldPtr (.inst 7) 0)⟩,
    ⟨9, 2, (.store (.inst 8) (.inst 3))⟩,
    ⟨10, 3, (.fieldPtr (.inst 7) 1)⟩,
    ⟨11, 2, (.store (.inst 10) (.inst 0))⟩,
    ⟨12, 2, (.dbg (some "c1") (some (.inst 7)))⟩,
    ⟨13, 2, (.line 4)⟩,
    ⟨14, 4, .alloc⟩,
    ⟨15, 5, (.fieldPtr (.inst 14) 0)⟩,
    ⟨16, 2, (.store (.inst 15) (.inst 3))⟩,
    ⟨17, 3, (.fieldPtr (.inst 14) 1)⟩,
    ⟨18, 2, (.store (.inst 17) (.inst 1))⟩,
    ⟨19, 2, (.dbg (some "c2") (some (.inst 14)))⟩,
    ⟨20, 2, (.line 5)⟩,
    ⟨22, 6, (.aggregateInit #[(.inst 7)])⟩,
    ⟨24, 2, (.line 5)⟩,
    ⟨25, 7, (.call (.func "Thread.spawn__anon_38b097f79758" false (some "threads.writeFlag")) #[(.agg 9 #[(.int 10 (16777216 : Int)), (.optNull 11)]), (.inst 22)])⟩,
    ⟨31, 12, (.try (.inst 25) #[⟨26, 13, (.errCode (.inst 25))⟩,
    ⟨27, 2, (.line 5)⟩,
    ⟨28, 14, (.bitcast false (.inst 26))⟩,
    ⟨29, 1, (.wrapErr (.inst 28))⟩,
    ⟨30, 15, (.ret (.inst 29))⟩])⟩,
    ⟨32, 16, .alloc⟩,
    ⟨33, 2, (.store (.inst 32) (.inst 31))⟩,
    ⟨34, 17, (.bitcast false (.inst 32))⟩,
    ⟨35, 2, (.dbg (some "h1") (some (.inst 31)))⟩,
    ⟨36, 2, (.line 7)⟩,
    ⟨38, 6, (.aggregateInit #[(.inst 14)])⟩,
    ⟨40, 2, (.line 7)⟩,
    ⟨41, 7, (.call (.func "Thread.spawn__anon_38b097f79758" false (some "threads.writeFlag")) #[(.agg 9 #[(.int 10 (16777216 : Int)), (.optNull 11)]), (.inst 38)])⟩,
    ⟨51, 12, (.try (.inst 41) #[⟨42, 13, (.errCode (.inst 41))⟩,
    ⟨43, 2, (.line 6)⟩,
    ⟨44, 12, (.load (.inst 34))⟩,
    ⟨45, 2, (.line 6)⟩,
    ⟨46, 2, (.call (.func "Thread.join" false none) #[(.inst 44)])⟩,
    ⟨47, 2, (.line 7)⟩,
    ⟨48, 14, (.bitcast false (.inst 42))⟩,
    ⟨49, 1, (.wrapErr (.inst 48))⟩,
    ⟨50, 15, (.ret (.inst 49))⟩])⟩,
    ⟨52, 16, .alloc⟩,
    ⟨53, 2, (.store (.inst 52) (.inst 51))⟩,
    ⟨54, 17, (.bitcast false (.inst 52))⟩,
    ⟨55, 2, (.dbg (some "h2") (some (.inst 51)))⟩,
    ⟨56, 2, (.line 8)⟩,
    ⟨57, 12, (.load (.inst 34))⟩,
    ⟨58, 2, (.line 8)⟩,
    ⟨59, 2, (.call (.func "Thread.join" false none) #[(.inst 57)])⟩,
    ⟨60, 2, (.line 9)⟩,
    ⟨61, 12, (.load (.inst 54))⟩,
    ⟨62, 2, (.line 9)⟩,
    ⟨63, 2, (.call (.func "Thread.join" false none) #[(.inst 61)])⟩,
    ⟨64, 2, (.line 10)⟩,
    ⟨65, 0, (.load (.inst 3))⟩,
    ⟨66, 2, (.line 10)⟩,
    ⟨67, 1, (.wrapErrPayload (.inst 65))⟩,
    ⟨68, 15, (.ret (.inst 67))⟩] }

/-- `threads.swapFlag` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_8 : Func :=
  { source_8 with body :=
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
    ⟨10, 0, (.load (.inst 3))⟩,
    ⟨11, 6, (.fieldPtr (.inst 10) 1)⟩,
    ⟨12, 7, (.load (.inst 11))⟩,
    ⟨13, 1, (.line 2)⟩,
    ⟨14, 7, (.block #[⟨15, 1, (.dbg (some "self") (some (.inst 8)))⟩,
    ⟨16, 1, (.dbg (some "operand") (some (.inst 12)))⟩,
    ⟨17, 1, (.dbg (some "order") (some (.enumTag 8 (5 : Int))))⟩,
    ⟨18, 4, .alloc⟩,
    ⟨19, 1, (.store (.inst 18) (.inst 8))⟩,
    ⟨20, 9, (.bitcast false (.inst 18))⟩,
    ⟨21, 1, (.line 2)⟩,
    ⟨22, 5, (.load (.inst 20))⟩,
    ⟨23, 6, (.fieldPtr (.inst 22) 0)⟩,
    ⟨24, 7, (.atomicRmw .xchg .seqCst (.inst 23) (.inst 12))⟩,
    ⟨25, 1, (.line 2)⟩,
    ⟨26, 10, (.br 14 (.inst 24))⟩])⟩,
    ⟨27, 10, (.ret .void)⟩] }

/-- `threads.writeFlag` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_9 : Func :=
  { source_9 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 2, .alloc⟩,
    ⟨2, 1, (.store (.inst 1) (.inst 0))⟩,
    ⟨3, 3, (.bitcast false (.inst 1))⟩,
    ⟨4, 1, (.line 2)⟩,
    ⟨5, 0, (.load (.inst 3))⟩,
    ⟨6, 4, (.fieldPtr (.inst 5) 0)⟩,
    ⟨7, 5, (.load (.inst 6))⟩,
    ⟨8, 1, (.line 2)⟩,
    ⟨9, 0, (.load (.inst 3))⟩,
    ⟨10, 5, (.fieldPtr (.inst 9) 1)⟩,
    ⟨11, 6, (.load (.inst 10))⟩,
    ⟨12, 1, (.store (.inst 7) (.inst 11))⟩,
    ⟨13, 7, (.ret .void)⟩] }

/-- `threads.xchgRace` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_10 : Func :=
  { source_10 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 0, (.arg 1)⟩,
    ⟨2, 2, (.line 2)⟩,
    ⟨3, 3, .alloc⟩,
    ⟨4, 2, (.line 2)⟩,
    ⟨5, 4, (.call (.func "atomic.Value(u32).init" false none) #[(.int 0 (0 : Int))])⟩,
    ⟨6, 2, (.store (.inst 3) (.inst 5))⟩,
    ⟨8, 2, (.dbg (some "flag") (some (.inst 3)))⟩,
    ⟨9, 2, (.line 3)⟩,
    ⟨10, 6, .alloc⟩,
    ⟨11, 7, (.fieldPtr (.inst 10) 0)⟩,
    ⟨12, 2, (.store (.inst 11) (.inst 3))⟩,
    ⟨13, 8, (.fieldPtr (.inst 10) 1)⟩,
    ⟨14, 2, (.store (.inst 13) (.inst 0))⟩,
    ⟨15, 2, (.dbg (some "c1") (some (.inst 10)))⟩,
    ⟨16, 2, (.line 4)⟩,
    ⟨17, 6, .alloc⟩,
    ⟨18, 7, (.fieldPtr (.inst 17) 0)⟩,
    ⟨19, 2, (.store (.inst 18) (.inst 3))⟩,
    ⟨20, 8, (.fieldPtr (.inst 17) 1)⟩,
    ⟨21, 2, (.store (.inst 20) (.inst 1))⟩,
    ⟨22, 2, (.dbg (some "c2") (some (.inst 17)))⟩,
    ⟨23, 2, (.line 5)⟩,
    ⟨25, 9, (.aggregateInit #[(.inst 10)])⟩,
    ⟨27, 2, (.line 5)⟩,
    ⟨28, 10, (.call (.func "Thread.spawn__anon_5f7c1be7b058" false (some "threads.swapFlag")) #[(.agg 12 #[(.int 13 (16777216 : Int)), (.optNull 14)]), (.inst 25)])⟩,
    ⟨34, 15, (.try (.inst 28) #[⟨29, 16, (.errCode (.inst 28))⟩,
    ⟨30, 2, (.line 5)⟩,
    ⟨31, 17, (.bitcast false (.inst 29))⟩,
    ⟨32, 1, (.wrapErr (.inst 31))⟩,
    ⟨33, 18, (.ret (.inst 32))⟩])⟩,
    ⟨35, 19, .alloc⟩,
    ⟨36, 2, (.store (.inst 35) (.inst 34))⟩,
    ⟨37, 20, (.bitcast false (.inst 35))⟩,
    ⟨38, 2, (.dbg (some "h1") (some (.inst 34)))⟩,
    ⟨39, 2, (.line 7)⟩,
    ⟨41, 9, (.aggregateInit #[(.inst 17)])⟩,
    ⟨43, 2, (.line 7)⟩,
    ⟨44, 10, (.call (.func "Thread.spawn__anon_5f7c1be7b058" false (some "threads.swapFlag")) #[(.agg 12 #[(.int 13 (16777216 : Int)), (.optNull 14)]), (.inst 41)])⟩,
    ⟨54, 15, (.try (.inst 44) #[⟨45, 16, (.errCode (.inst 44))⟩,
    ⟨46, 2, (.line 6)⟩,
    ⟨47, 15, (.load (.inst 37))⟩,
    ⟨48, 2, (.line 6)⟩,
    ⟨49, 2, (.call (.func "Thread.join" false none) #[(.inst 47)])⟩,
    ⟨50, 2, (.line 7)⟩,
    ⟨51, 17, (.bitcast false (.inst 45))⟩,
    ⟨52, 1, (.wrapErr (.inst 51))⟩,
    ⟨53, 18, (.ret (.inst 52))⟩])⟩,
    ⟨55, 19, .alloc⟩,
    ⟨56, 2, (.store (.inst 55) (.inst 54))⟩,
    ⟨57, 20, (.bitcast false (.inst 55))⟩,
    ⟨58, 2, (.dbg (some "h2") (some (.inst 54)))⟩,
    ⟨59, 2, (.line 8)⟩,
    ⟨60, 15, (.load (.inst 37))⟩,
    ⟨61, 2, (.line 8)⟩,
    ⟨62, 2, (.call (.func "Thread.join" false none) #[(.inst 60)])⟩,
    ⟨63, 2, (.line 9)⟩,
    ⟨64, 15, (.load (.inst 57))⟩,
    ⟨65, 2, (.line 9)⟩,
    ⟨66, 2, (.call (.func "Thread.join" false none) #[(.inst 64)])⟩,
    ⟨67, 2, (.line 10)⟩,
    ⟨68, 22, (.bitcast false (.inst 3))⟩,
    ⟨69, 2, (.line 10)⟩,
    ⟨70, 0, (.block #[⟨71, 2, (.dbg (some "self") (some (.inst 68)))⟩,
    ⟨72, 2, (.dbg (some "order") (some (.enumTag 23 (5 : Int))))⟩,
    ⟨73, 24, .alloc⟩,
    ⟨74, 2, (.store (.inst 73) (.inst 68))⟩,
    ⟨75, 25, (.bitcast false (.inst 73))⟩,
    ⟨76, 2, (.line 2)⟩,
    ⟨77, 22, (.load (.inst 75))⟩,
    ⟨78, 26, (.fieldPtr (.inst 77) 0)⟩,
    ⟨79, 0, (.atomicLoad (.inst 78) .seqCst)⟩,
    ⟨80, 2, (.line 2)⟩,
    ⟨81, 18, (.br 70 (.inst 79))⟩])⟩,
    ⟨82, 2, (.line 10)⟩,
    ⟨83, 1, (.wrapErrPayload (.inst 70))⟩,
    ⟨84, 18, (.ret (.inst 83))⟩] }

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
def rawSteps_1 : List Step := [(.rename (.node (.node (.node .nil 0 0 .nil) 1 5 (.node .nil 2 1 .nil)) 3 2 (.node (.node .nil 4 3 .nil) 5 6 (.node .nil 6 4 .nil))) (.node (.node (.node .nil 0 0 .nil) 1 2 (.node .nil 2 3 .nil)) 3 4 (.node (.node .nil 4 6 .nil) 5 1 (.node .nil 6 5 .nil))) 7)]

/-- The steps from `raw_2` to `source_2`. -/
def rawSteps_2 : List Step := [(.copies [1, 2, 3, 14, 20, 29, 30, 31, 33]), (.rename (.node (.node (.node (.node (.node .nil 0 0 .nil) 4 24 (.node .nil 5 1 (.node .nil 6 2 .nil))) 7 25 (.node (.node .nil 8 3 .nil) 9 4 (.node .nil 10 5 (.node .nil 11 26 .nil)))) 12 6 (.node (.node (.node .nil 13 27 .nil) 15 7 (.node .nil 16 8 (.node .nil 17 9 .nil))) 19 28 (.node (.node .nil 21 11 .nil) 22 29 (.node .nil 23 12 (.node .nil 24 30 .nil))))) 25 13 (.node (.node (.node (.node .nil 26 31 .nil) 27 32 (.node .nil 28 33 (.node .nil 32 34 .nil))) 34 14 (.node (.node .nil 35 15 .nil) 36 35 (.node .nil 37 16 (.node .nil 38 36 .nil)))) 39 37 (.node (.node (.node .nil 41 38 .nil) 42 17 (.node .nil 43 39 (.node .nil 44 18 .nil))) 45 19 (.node (.node .nil 46 20 (.node .nil 47 21 .nil)) 48 10 (.node .nil 49 22 (.node .nil 50 23 .nil)))))) (.node (.node (.node (.node (.node .nil 0 0 .nil) 1 5 (.node .nil 2 6 (.node .nil 3 8 .nil))) 4 9 (.node (.node .nil 5 10 .nil) 6 12 (.node .nil 7 15 (.node .nil 8 16 .nil)))) 9 17 (.node (.node (.node .nil 10 48 .nil) 11 21 (.node .nil 12 23 (.node .nil 13 25 .nil))) 14 34 (.node (.node .nil 15 35 .nil) 16 37 (.node .nil 17 42 (.node .nil 18 44 .nil))))) 19 45 (.node (.node (.node (.node .nil 20 46 .nil) 21 47 (.node .nil 22 49 (.node .nil 23 50 .nil))) 24 4 (.node (.node .nil 25 7 .nil) 26 11 (.node .nil 27 13 (.node .nil 28 19 .nil)))) 29 22 (.node (.node (.node .nil 30 24 .nil) 31 26 (.node .nil 32 27 (.node .nil 33 28 .nil))) 34 32 (.node (.node .nil 35 36 (.node .nil 36 38 .nil)) 37 39 (.node .nil 38 41 (.node .nil 39 43 .nil)))))) 40)]

/-- The steps from `raw_3` to `source_3`. -/
def rawSteps_3 : List Step := [(.copies [1, 2, 3, 7, 18, 19, 20, 22, 29, 38, 39, 40, 42]), (.rename (.node (.node (.node (.node (.node .nil 0 0 .nil) 4 19 (.node .nil 5 1 .nil)) 6 20 (.node (.node .nil 8 2 .nil) 9 21 (.node .nil 10 3 (.node .nil 11 22 .nil)))) 12 4 (.node (.node (.node .nil 13 23 .nil) 14 24 (.node .nil 15 25 (.node .nil 16 26 .nil))) 17 27 (.node (.node .nil 21 28 .nil) 23 5 (.node .nil 24 6 (.node .nil 25 29 .nil))))) 26 7 (.node (.node (.node (.node .nil 27 8 .nil) 28 30 (.node .nil 30 10 (.node .nil 31 31 .nil))) 32 11 (.node (.node .nil 33 32 .nil) 34 12 (.node .nil 35 33 (.node .nil 36 34 .nil)))) 37 35 (.node (.node (.node .nil 41 36 .nil) 43 13 (.node .nil 44 14 (.node .nil 45 37 .nil))) 46 15 (.node (.node .nil 47 16 .nil) 48 17 (.node .nil 49 9 (.node .nil 50 18 .nil)))))) (.node (.node (.node (.node (.node .nil 0 0 .nil) 1 5 (.node .nil 2 8 .nil)) 3 10 (.node (.node .nil 4 12 .nil) 5 23 (.node .nil 6 24 (.node .nil 7 26 .nil)))) 8 27 (.node (.node (.node .nil 9 49 .nil) 10 30 (.node .nil 11 32 (.node .nil 12 34 .nil))) 13 43 (.node (.node .nil 14 44 .nil) 15 46 (.node .nil 16 47 (.node .nil 17 48 .nil))))) 18 50 (.node (.node (.node (.node .nil 19 4 .nil) 20 6 (.node .nil 21 9 (.node .nil 22 11 .nil))) 23 13 (.node (.node .nil 24 14 .nil) 25 15 (.node .nil 26 16 (.node .nil 27 17 .nil)))) 28 21 (.node (.node (.node .nil 29 25 .nil) 30 28 (.node .nil 31 31 (.node .nil 32 33 .nil))) 33 35 (.node (.node .nil 34 36 .nil) 35 37 (.node .nil 36 41 (.node .nil 37 45 .nil)))))) 38)]

/-- The steps from `raw_4` to `source_4`. -/
def rawSteps_4 : List Step := [(.copies [34, 35, 36, 46, 54, 55, 56, 59, 63, 72, 73, 74, 76, 87, 88, 89, 91]), (.rename (.node (.node (.node (.node (.node (.node .nil 0 42 .nil) 1 0 (.node .nil 2 43 .nil)) 4 1 (.node (.node .nil 5 2 .nil) 7 44 (.node .nil 8 45 (.node .nil 9 3 .nil)))) 10 46 (.node (.node (.node .nil 11 4 .nil) 12 5 (.node .nil 14 47 (.node .nil 15 48 .nil))) 16 6 (.node (.node .nil 17 7 .nil) 18 8 (.node .nil 19 9 (.node .nil 20 10 .nil))))) 21 49 (.node (.node (.node (.node .nil 22 50 .nil) 24 11 (.node .nil 26 51 (.node .nil 27 12 .nil))) 28 14 (.node (.node .nil 29 52 .nil) 30 15 (.node .nil 31 16 (.node .nil 32 17 .nil)))) 33 13 (.node (.node (.node .nil 37 53 .nil) 38 54 (.node .nil 40 18 (.node .nil 42 55 .nil))) 43 19 (.node (.node .nil 44 21 .nil) 45 56 (.node .nil 47 57 (.node .nil 48 22 .nil)))))) 49 58 (.node (.node (.node (.node (.node .nil 50 23 .nil) 51 24 (.node .nil 52 25 (.node .nil 53 20 .nil))) 57 59 (.node (.node .nil 58 60 .nil) 60 61 (.node .nil 61 26 (.node .nil 62 62 .nil)))) 64 63 (.node (.node (.node .nil 65 27 .nil) 66 64 (.node .nil 67 28 (.node .nil 68 65 .nil))) 69 29 (.node (.node .nil 70 66 .nil) 71 67 (.node .nil 75 68 (.node .nil 77 30 .nil))))) 78 31 (.node (.node (.node (.node .nil 79 69 .nil) 80 32 (.node .nil 81 70 (.node .nil 82 33 .nil))) 83 71 (.node (.node .nil 84 34 .nil) 85 72 (.node .nil 86 73 (.node .nil 90 74 .nil)))) 92 35 (.node (.node (.node .nil 93 36 .nil) 94 75 (.node .nil 95 37 (.node .nil 96 38 .nil))) 97 76 (.node (.node .nil 98 39 .nil) 99 77 (.node .nil 100 40 (.node .nil 101 41 .nil))))))) (.node (.node (.node (.node (.node (.node .nil 0 1 .nil) 1 4 (.node .nil 2 5 .nil)) 3 9 (.node (.node .nil 4 11 .nil) 5 12 (.node .nil 6 16 (.node .nil 7 17 .nil)))) 8 18 (.node (.node (.node .nil 9 19 .nil) 10 20 (.node .nil 11 24 (.node .nil 12 27 .nil))) 13 33 (.node (.node .nil 14 28 .nil) 15 30 (.node .nil 16 31 (.node .nil 17 32 .nil))))) 18 40 (.node (.node (.node (.node .nil 19 43 .nil) 20 53 (.node .nil 21 44 (.node .nil 22 48 .nil))) 23 50 (.node (.node .nil 24 51 .nil) 25 52 (.node .nil 26 61 (.node .nil 27 65 .nil)))) 28 67 (.node (.node (.node .nil 29 69 .nil) 30 77 (.node .nil 31 78 (.node .nil 32 80 .nil))) 33 82 (.node (.node .nil 34 84 .nil) 35 92 (.node .nil 36 93 (.node .nil 37 95 .nil)))))) 38 96 (.node (.node (.node (.node (.node .nil 39 98 .nil) 40 100 (.node .nil 41 101 (.node .nil 42 0 .nil))) 43 2 (.node (.node .nil 44 7 .nil) 45 8 (.node .nil 46 10 (.node .nil 47 14 .nil)))) 48 15 (.node (.node (.node .nil 49 21 .nil) 50 22 (.node .nil 51 26 (.node .nil 52 29 .nil))) 53 37 (.node (.node .nil 54 38 .nil) 55 42 (.node .nil 56 45 (.node .nil 57 47 .nil))))) 58 49 (.node (.node (.node (.node .nil 59 57 .nil) 60 58 (.node .nil 61 60 (.node .nil 62 62 .nil))) 63 64 (.node (.node .nil 64 66 .nil) 65 68 (.node .nil 66 70 (.node .nil 67 71 .nil)))) 68 75 (.node (.node (.node .nil 69 79 .nil) 70 81 (.node .nil 71 83 (.node .nil 72 85 .nil))) 73 86 (.node (.node .nil 74 90 .nil) 75 94 (.node .nil 76 97 (.node .nil 77 99 .nil))))))) 78)]

/-- The steps from `raw_5` to `source_5`. -/
def rawSteps_5 : List Step := [(.copies [36, 37, 38, 48, 56, 57, 58, 61, 65]), (.rename (.node (.node (.node (.node (.node .nil 0 0 (.node .nil 1 1 .nil)) 2 38 (.node (.node .nil 3 2 .nil) 4 3 (.node .nil 5 39 .nil))) 6 40 (.node (.node (.node .nil 7 4 .nil) 8 5 (.node .nil 9 41 .nil)) 10 42 (.node (.node .nil 11 6 .nil) 12 7 (.node .nil 13 8 .nil)))) 14 9 (.node (.node (.node (.node .nil 15 10 .nil) 16 43 (.node .nil 17 44 .nil)) 18 11 (.node (.node .nil 19 12 .nil) 20 13 (.node .nil 21 14 .nil))) 22 15 (.node (.node (.node .nil 23 45 .nil) 24 46 (.node .nil 26 16 .nil)) 28 47 (.node (.node .nil 29 17 .nil) 30 19 (.node .nil 31 48 .nil))))) 32 20 (.node (.node (.node (.node (.node .nil 33 21 .nil) 34 22 (.node .nil 35 18 .nil)) 39 49 (.node (.node .nil 40 50 .nil) 42 23 (.node .nil 44 51 .nil))) 45 24 (.node (.node (.node .nil 46 26 .nil) 47 52 (.node .nil 49 53 .nil)) 50 27 (.node (.node .nil 51 54 .nil) 52 28 (.node .nil 53 29 .nil)))) 54 30 (.node (.node (.node (.node .nil 55 25 .nil) 59 55 (.node .nil 60 56 .nil)) 62 57 (.node (.node .nil 63 31 .nil) 64 58 (.node .nil 66 59 .nil))) 67 32 (.node (.node (.node .nil 68 60 .nil) 69 33 (.node .nil 70 34 .nil)) 71 35 (.node (.node .nil 72 61 .nil) 73 36 (.node .nil 74 37 .nil)))))) (.node (.node (.node (.node (.node .nil 0 0 (.node .nil 1 1 .nil)) 2 3 (.node (.node .nil 3 4 .nil) 4 7 (.node .nil 5 8 .nil))) 6 11 (.node (.node (.node .nil 7 12 .nil) 8 13 (.node .nil 9 14 .nil)) 10 15 (.node (.node .nil 11 18 .nil) 12 19 (.node .nil 13 20 .nil)))) 14 21 (.node (.node (.node (.node .nil 15 22 .nil) 16 26 (.node .nil 17 29 .nil)) 18 35 (.node (.node .nil 19 30 .nil) 20 32 (.node .nil 21 33 .nil))) 22 34 (.node (.node (.node .nil 23 42 .nil) 24 45 (.node .nil 25 55 .nil)) 26 46 (.node (.node .nil 27 50 .nil) 28 52 (.node .nil 29 53 .nil))))) 30 54 (.node (.node (.node (.node (.node .nil 31 63 .nil) 32 67 (.node .nil 33 69 .nil)) 34 70 (.node (.node .nil 35 71 .nil) 36 73 (.node .nil 37 74 .nil))) 38 2 (.node (.node (.node .nil 39 5 .nil) 40 6 (.node .nil 41 9 .nil)) 42 10 (.node (.node .nil 43 16 .nil) 44 17 (.node .nil 45 23 .nil)))) 46 24 (.node (.node (.node (.node .nil 47 28 .nil) 48 31 (.node .nil 49 39 .nil)) 50 40 (.node (.node .nil 51 44 .nil) 52 47 (.node .nil 53 49 .nil))) 54 51 (.node (.node (.node .nil 55 59 .nil) 56 60 (.node .nil 57 62 .nil)) 58 64 (.node (.node .nil 59 66 .nil) 60 68 (.node .nil 61 72 .nil)))))) 62)]

/-- The steps from `raw_6` to `source_6`. -/
def rawSteps_6 : List Step := [(.copies [90, 91, 92, 95, 135, 136, 137, 140, 158, 159, 160, 162]), (.debug [1, 3, 8, 9, 12, 15, 23, 24, 29, 30, 37, 40, 41, 44, 47, 55, 57, 58, 62, 65, 68, 70, 93, 94, 96, 98, 99, 106, 112, 114, 117, 118, 127, 138, 139, 142, 144, 145, 152, 154, 156, 157, 161, 165, 167]), (.drop [] [(134, .pair false)] (.node (.node (.node (.node (.node (.node .nil 0 0 (.node .nil 2 3 .nil)) 5 4 (.node .nil 6 2 (.node .nil 10 6 .nil))) 11 2 (.node (.node .nil 13 8 (.node .nil 14 2 .nil)) 16 2 (.node (.node .nil 17 10 .nil) 18 9 (.node .nil 19 2 .nil)))) 20 11 (.node (.node (.node .nil 21 12 (.node .nil 22 13 .nil)) 25 14 (.node (.node .nil 26 2 .nil) 27 15 (.node .nil 28 2 .nil))) 31 10 (.node (.node .nil 32 10 (.node .nil 33 10 .nil)) 34 9 (.node (.node .nil 35 2 .nil) 36 10 (.node .nil 38 16 .nil))))) 39 2 (.node (.node (.node (.node .nil 42 8 (.node .nil 43 2 .nil)) 45 8 (.node (.node .nil 46 2 .nil) 48 2 (.node .nil 49 10 .nil))) 50 9 (.node (.node .nil 51 2 (.node .nil 52 11 .nil)) 53 12 (.node (.node .nil 54 18 .nil) 56 13 (.node .nil 60 19 .nil)))) 63 20 (.node (.node (.node .nil 64 25 (.node .nil 66 8 .nil)) 67 2 (.node (.node .nil 69 9 .nil) 71 26 (.node .nil 72 26 .nil))) 73 9 (.node (.node .nil 74 12 (.node .nil 75 10 .nil)) 76 10 (.node (.node .nil 77 2 .nil) 78 10 (.node .nil 79 10 .nil)))))) 80 28 (.node (.node (.node (.node (.node .nil 81 9 (.node .nil 82 2 .nil)) 83 10 (.node .nil 84 9 (.node .nil 85 2 .nil))) 86 11 (.node (.node .nil 87 11 (.node .nil 88 12 .nil)) 89 24 (.node (.node .nil 97 2 .nil) 100 10 (.node .nil 101 10 .nil)))) 102 10 (.node (.node (.node .nil 103 9 (.node .nil 104 2 .nil)) 105 10 (.node (.node .nil 107 31 .nil) 108 1 (.node .nil 109 10 .nil))) 110 24 (.node (.node .nil 111 2 (.node .nil 113 9 .nil)) 115 9 (.node (.node .nil 116 2 .nil) 119 10 (.node .nil 120 10 .nil))))) 121 10 (.node (.node (.node (.node .nil 122 9 (.node .nil 123 2 .nil)) 124 10 (.node (.node .nil 125 8 .nil) 126 2 (.node .nil 128 2 .nil))) 129 10 (.node (.node .nil 130 9 (.node .nil 131 2 .nil)) 132 11 (.node (.node .nil 133 12 .nil) 134 18 (.node .nil 141 24 .nil)))) 143 2 (.node (.node (.node .nil 146 10 (.node .nil 147 10 .nil)) 148 10 (.node (.node .nil 149 9 .nil) 150 2 (.node .nil 151 10 .nil))) 153 34 (.node (.node .nil 155 0 (.node .nil 163 38 .nil)) 164 0 (.node (.node .nil 166 10 .nil) 168 1 (.node .nil 169 10 .nil)))))))), (.rename (.node (.node (.node (.node (.node (.node .nil 0 0 (.node .nil 2 1 .nil)) 5 2 (.node .nil 6 3 (.node .nil 10 4 .nil))) 11 5 (.node (.node .nil 13 6 (.node .nil 14 7 .nil)) 16 8 (.node (.node .nil 17 9 .nil) 18 10 (.node .nil 19 11 .nil)))) 20 12 (.node (.node (.node .nil 21 13 (.node .nil 22 15 .nil)) 25 16 (.node (.node .nil 26 17 .nil) 27 18 (.node .nil 28 19 .nil))) 31 20 (.node (.node .nil 32 21 (.node .nil 33 14 .nil)) 34 22 (.node (.node .nil 35 23 .nil) 36 24 (.node .nil 38 25 .nil))))) 39 26 (.node (.node (.node (.node .nil 42 27 (.node .nil 43 28 .nil)) 45 29 (.node .nil 46 30 (.node .nil 48 31 .nil))) 49 32 (.node (.node .nil 50 33 (.node .nil 51 34 .nil)) 52 35 (.node (.node .nil 53 36 .nil) 54 38 (.node .nil 56 39 .nil)))) 60 40 (.node (.node (.node .nil 63 41 (.node .nil 64 43 .nil)) 66 44 (.node (.node .nil 67 45 .nil) 69 46 (.node .nil 71 47 .nil))) 72 48 (.node (.node .nil 73 49 (.node .nil 74 50 .nil)) 75 54 (.node (.node .nil 76 55 .nil) 77 51 (.node .nil 78 52 .nil)))))) 79 53 (.node (.node (.node (.node (.node .nil 80 56 (.node .nil 81 57 .nil)) 82 58 (.node .nil 83 59 (.node .nil 84 60 .nil))) 85 61 (.node (.node .nil 86 62 (.node .nil 87 63 .nil)) 88 64 (.node (.node .nil 89 66 .nil) 97 67 (.node .nil 100 68 .nil)))) 101 69 (.node (.node (.node .nil 102 65 (.node .nil 103 70 .nil)) 104 71 (.node (.node .nil 105 72 .nil) 107 73 (.node .nil 108 74 .nil))) 109 75 (.node (.node .nil 110 42 (.node .nil 111 76 .nil)) 113 77 (.node (.node .nil 115 78 .nil) 116 79 (.node .nil 119 80 .nil))))) 120 81 (.node (.node (.node (.node .nil 121 37 (.node .nil 122 82 .nil)) 123 83 (.node (.node .nil 124 84 .nil) 125 85 (.node .nil 126 86 .nil))) 128 87 (.node (.node .nil 129 88 (.node .nil 130 89 .nil)) 131 90 (.node (.node .nil 132 91 .nil) 133 92 (.node .nil 141 94 .nil)))) 143 95 (.node (.node (.node .nil 146 96 (.node .nil 147 97 .nil)) 148 93 (.node (.node .nil 149 98 .nil) 150 99 (.node .nil 151 100 .nil))) 153 101 (.node (.node .nil 155 102 (.node .nil 163 103 .nil)) 164 104 (.node (.node .nil 166 105 .nil) 168 106 (.node .nil 169 107 .nil))))))) (.node (.node (.node (.node (.node (.node .nil 0 0 (.node .nil 1 2 .nil)) 2 5 (.node .nil 3 6 (.node .nil 4 10 .nil))) 5 11 (.node (.node .nil 6 13 (.node .nil 7 14 .nil)) 8 16 (.node (.node .nil 9 17 .nil) 10 18 (.node .nil 11 19 .nil)))) 12 20 (.node (.node (.node .nil 13 21 (.node .nil 14 33 .nil)) 15 22 (.node (.node .nil 16 25 .nil) 17 26 (.node .nil 18 27 .nil))) 19 28 (.node (.node .nil 20 31 (.node .nil 21 32 .nil)) 22 34 (.node (.node .nil 23 35 .nil) 24 36 (.node .nil 25 38 .nil))))) 26 39 (.node (.node (.node (.node .nil 27 42 (.node .nil 28 43 .nil)) 29 45 (.node .nil 30 46 (.node .nil 31 48 .nil))) 32 49 (.node (.node .nil 33 50 (.node .nil 34 51 .nil)) 35 52 (.node (.node .nil 36 53 .nil) 37 121 (.node .nil 38 54 .nil)))) 39 56 (.node (.node (.node .nil 40 60 (.node .nil 41 63 .nil)) 42 110 (.node (.node .nil 43 64 .nil) 44 66 (.node .nil 45 67 .nil))) 46 69 (.node (.node .nil 47 71 (.node .nil 48 72 .nil)) 49 73 (.node (.node .nil 50 74 .nil) 51 77 (.node .nil 52 78 .nil)))))) 53 79 (.node (.node (.node (.node (.node .nil 54 75 (.node .nil 55 76 .nil)) 56 80 (.node .nil 57 81 (.node .nil 58 82 .nil))) 59 83 (.node (.node .nil 60 84 (.node .nil 61 85 .nil)) 62 86 (.node (.node .nil 63 87 .nil) 64 88 (.node .nil 65 102 .nil)))) 66 89 (.node (.node (.node .nil 67 97 (.node .nil 68 100 .nil)) 69 101 (.node (.node .nil 70 103 .nil) 71 104 (.node .nil 72 105 .nil))) 73 107 (.node (.node .nil 74 108 (.node .nil 75 109 .nil)) 76 111 (.node (.node .nil 77 113 .nil) 78 115 (.node .nil 79 116 .nil))))) 80 119 (.node (.node (.node (.node .nil 81 120 (.node .nil 82 122 .nil)) 83 123 (.node (.node .nil 84 124 .nil) 85 125 (.node .nil 86 126 .nil))) 87 128 (.node (.node .nil 88 129 (.node .nil 89 130 .nil)) 90 131 (.node (.node .nil 91 132 .nil) 92 133 (.node .nil 93 148 .nil)))) 94 141 (.node (.node (.node .nil 95 143 (.node .nil 96 146 .nil)) 97 147 (.node (.node .nil 98 149 .nil) 99 150 (.node .nil 100 151 .nil))) 101 153 (.node (.node .nil 102 155 (.node .nil 103 163 .nil)) 104 164 (.node (.node .nil 105 166 .nil) 106 168 (.node .nil 107 169 .nil))))))) 108)]

/-- The debug information without which the two agree. -/
def rawBack_6 : List Step := [(.debug [108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151])]

/-- The steps from `raw_7` to `source_7`. -/
def rawSteps_7 : List Step := [(.copies [32, 33, 34, 44, 52, 53, 54, 57, 61]), (.rename (.node (.node (.node (.node (.node .nil 0 0 (.node .nil 1 1 .nil)) 2 34 (.node (.node .nil 3 2 .nil) 4 3 (.node .nil 5 35 .nil))) 6 36 (.node (.node .nil 7 4 (.node .nil 8 5 .nil)) 9 6 (.node (.node .nil 10 7 .nil) 11 8 (.node .nil 12 37 .nil)))) 13 38 (.node (.node (.node .nil 14 9 (.node .nil 15 10 .nil)) 16 11 (.node (.node .nil 17 12 .nil) 18 13 (.node .nil 19 39 .nil))) 20 40 (.node (.node .nil 22 14 (.node .nil 24 41 .nil)) 25 15 (.node (.node .nil 26 17 .nil) 27 42 (.node .nil 28 18 .nil))))) 29 19 (.node (.node (.node (.node .nil 30 20 (.node .nil 31 16 .nil)) 35 43 (.node (.node .nil 36 44 .nil) 38 21 (.node .nil 40 45 .nil))) 41 22 (.node (.node .nil 42 24 (.node .nil 43 46 .nil)) 45 47 (.node (.node .nil 46 25 .nil) 47 48 (.node .nil 48 26 .nil)))) 49 27 (.node (.node (.node .nil 50 28 (.node .nil 51 23 .nil)) 55 49 (.node (.node .nil 56 50 .nil) 58 51 (.node .nil 59 29 .nil))) 60 52 (.node (.node (.node .nil 62 53 .nil) 63 30 (.node .nil 64 54 .nil)) 65 31 (.node (.node .nil 66 55 .nil) 67 32 (.node .nil 68 33 .nil)))))) (.node (.node (.node (.node (.node .nil 0 0 (.node .nil 1 1 .nil)) 2 3 (.node (.node .nil 3 4 .nil) 4 7 (.node .nil 5 8 .nil))) 6 9 (.node (.node .nil 7 10 (.node .nil 8 11 .nil)) 9 14 (.node (.node .nil 10 15 .nil) 11 16 (.node .nil 12 17 .nil)))) 13 18 (.node (.node (.node .nil 14 22 (.node .nil 15 25 .nil)) 16 31 (.node (.node .nil 17 26 .nil) 18 28 (.node .nil 19 29 .nil))) 20 30 (.node (.node .nil 21 38 (.node .nil 22 41 .nil)) 23 51 (.node (.node .nil 24 42 .nil) 25 46 (.node .nil 26 48 .nil))))) 27 49 (.node (.node (.node (.node .nil 28 50 (.node .nil 29 59 .nil)) 30 63 (.node (.node .nil 31 65 .nil) 32 67 (.node .nil 33 68 .nil))) 34 2 (.node (.node .nil 35 5 (.node .nil 36 6 .nil)) 37 12 (.node (.node .nil 38 13 .nil) 39 19 (.node .nil 40 20 .nil)))) 41 24 (.node (.node (.node .nil 42 27 (.node .nil 43 35 .nil)) 44 36 (.node (.node .nil 45 40 .nil) 46 43 (.node .nil 47 45 .nil))) 48 47 (.node (.node (.node .nil 49 55 .nil) 50 56 (.node .nil 51 58 .nil)) 52 60 (.node (.node .nil 53 62 .nil) 54 64 (.node .nil 55 66 .nil)))))) 56)]

/-- The steps from `raw_8` to `source_8`. -/
def rawSteps_8 : List Step := [(.copies [1, 2, 3, 5, 10, 18, 19, 20, 22]), (.rename (.node (.node (.node (.node .nil 0 0 .nil) 4 10 (.node .nil 6 1 (.node .nil 7 11 .nil))) 8 2 (.node (.node .nil 9 12 .nil) 11 3 (.node .nil 12 4 (.node .nil 13 13 .nil)))) 14 5 (.node (.node (.node .nil 15 14 .nil) 16 15 (.node .nil 17 16 (.node .nil 21 17 .nil))) 23 6 (.node (.node .nil 24 7 .nil) 25 18 (.node .nil 26 8 (.node .nil 27 9 .nil))))) (.node (.node (.node (.node .nil 0 0 .nil) 1 6 (.node .nil 2 8 (.node .nil 3 11 .nil))) 4 12 (.node (.node .nil 5 14 .nil) 6 23 (.node .nil 7 24 (.node .nil 8 26 .nil)))) 9 27 (.node (.node (.node .nil 10 4 .nil) 11 7 (.node .nil 12 9 (.node .nil 13 13 .nil))) 14 15 (.node (.node .nil 15 16 .nil) 16 17 (.node .nil 17 21 (.node .nil 18 25 .nil))))) 19)]

/-- The steps from `raw_9` to `source_9`. -/
def rawSteps_9 : List Step := [(.copies [1, 2, 3, 5, 9]), (.rename (.node (.node (.node .nil 0 0 .nil) 4 7 (.node .nil 6 1 (.node .nil 7 2 .nil))) 8 8 (.node (.node .nil 10 3 .nil) 11 4 (.node .nil 12 5 (.node .nil 13 6 .nil)))) (.node (.node (.node .nil 0 0 .nil) 1 6 (.node .nil 2 7 (.node .nil 3 10 .nil))) 4 11 (.node (.node .nil 5 12 .nil) 6 13 (.node .nil 7 4 (.node .nil 8 8 .nil)))) 9)]

/-- The steps from `raw_10` to `source_10`. -/
def rawSteps_10 : List Step := [(.copies [35, 36, 37, 47, 55, 56, 57, 60, 64, 73, 74, 75, 77]), (.rename (.node (.node (.node (.node (.node (.node .nil 0 0 .nil) 1 1 (.node .nil 2 39 .nil)) 3 2 (.node (.node .nil 4 40 .nil) 5 3 (.node .nil 6 4 .nil))) 8 41 (.node (.node (.node .nil 9 42 .nil) 10 5 (.node .nil 11 6 .nil)) 12 7 (.node (.node .nil 13 8 .nil) 14 9 (.node .nil 15 43 (.node .nil 16 44 .nil))))) 17 10 (.node (.node (.node (.node .nil 18 11 .nil) 19 12 (.node .nil 20 13 .nil)) 21 14 (.node (.node .nil 22 45 .nil) 23 46 (.node .nil 25 15 .nil))) 27 47 (.node (.node (.node .nil 28 16 .nil) 29 18 (.node .nil 30 48 .nil)) 31 19 (.node (.node .nil 32 20 .nil) 33 21 (.node .nil 34 17 (.node .nil 38 49 .nil)))))) 39 50 (.node (.node (.node (.node (.node .nil 41 22 .nil) 43 51 (.node .nil 44 23 .nil)) 45 25 (.node (.node .nil 46 52 .nil) 48 53 (.node .nil 49 26 .nil))) 50 54 (.node (.node (.node .nil 51 27 .nil) 52 28 (.node .nil 53 29 .nil)) 54 24 (.node (.node .nil 58 55 .nil) 59 56 (.node .nil 61 57 (.node .nil 62 30 .nil))))) 63 58 (.node (.node (.node (.node .nil 65 59 .nil) 66 31 (.node .nil 67 60 .nil)) 68 32 (.node (.node .nil 69 61 .nil) 70 33 (.node .nil 71 62 .nil))) 72 63 (.node (.node (.node .nil 76 64 .nil) 78 34 (.node .nil 79 35 .nil)) 80 65 (.node (.node .nil 81 36 .nil) 82 66 (.node .nil 83 37 (.node .nil 84 38 .nil))))))) (.node (.node (.node (.node (.node (.node .nil 0 0 .nil) 1 1 (.node .nil 2 3 .nil)) 3 5 (.node (.node .nil 4 6 .nil) 5 10 (.node .nil 6 11 .nil))) 7 12 (.node (.node (.node .nil 8 13 .nil) 9 14 (.node .nil 10 17 .nil)) 11 18 (.node (.node .nil 12 19 .nil) 13 20 (.node .nil 14 21 (.node .nil 15 25 .nil))))) 16 28 (.node (.node (.node (.node .nil 17 34 .nil) 18 29 (.node .nil 19 31 .nil)) 20 32 (.node (.node .nil 21 33 .nil) 22 41 (.node .nil 23 44 .nil))) 24 54 (.node (.node (.node .nil 25 45 .nil) 26 49 (.node .nil 27 51 .nil)) 28 52 (.node (.node .nil 29 53 .nil) 30 62 (.node .nil 31 66 (.node .nil 32 68 .nil)))))) 33 70 (.node (.node (.node (.node (.node .nil 34 78 .nil) 35 79 (.node .nil 36 81 .nil)) 37 83 (.node (.node .nil 38 84 .nil) 39 2 (.node .nil 40 4 .nil))) 41 8 (.node (.node (.node .nil 42 9 .nil) 43 15 (.node .nil 44 16 .nil)) 45 22 (.node (.node .nil 46 23 .nil) 47 27 (.node .nil 48 30 (.node .nil 49 38 .nil))))) 50 39 (.node (.node (.node (.node .nil 51 43 .nil) 52 46 (.node .nil 53 48 .nil)) 54 50 (.node (.node .nil 55 58 .nil) 56 59 (.node .nil 57 61 .nil))) 58 63 (.node (.node (.node .nil 59 65 .nil) 60 67 (.node .nil 61 69 .nil)) 62 71 (.node (.node .nil 63 72 .nil) 64 76 (.node .nil 65 80 (.node .nil 66 82 .nil))))))) 67)]

attribute [local cbv_eval] callee_6

set_option maxHeartbeats 868000 in
set_option cbv.maxSteps 1270000 in
set_option maxRecDepth 9850 in
/-- The steps from exported functions to the canonical ones, evaluated, and the names that each calls. -/
theorem raw_steps_0 :
    Walk.everyBody (callsTo false []) source_0.body.toList = true ∧
    Step.chain .eq rawSteps_0 raw_0 = Step.chain .eq [] source_0 ∧
    Walk.everyBody (callsTo false []) raw_0.body.toList = true ∧
    Walk.everyBody (callsTo false []) source_1.body.toList = true ∧
    Step.chain .eq rawSteps_1 raw_1 = Step.chain .eq [] source_1 ∧
    Walk.everyBody (callsTo false []) raw_1.body.toList = true ∧
    Step.chain .le rawSteps_2 raw_2 = Step.chain .eq [] source_2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cbv

set_option maxHeartbeats 756000 in
set_option cbv.maxSteps 990000 in
set_option maxRecDepth 8450 in
/-- The steps from exported functions to the canonical ones, evaluated, and the names that each calls. -/
theorem raw_steps_1 :
    Step.chain .le rawSteps_3 raw_3 = Step.chain .eq [] source_3 := by
  cbv

set_option maxHeartbeats 1092000 in
set_option cbv.maxSteps 1830000 in
set_option maxRecDepth 12650 in
/-- The steps from exported functions to the canonical ones, evaluated, and the names that each calls. -/
theorem raw_steps_2 :
    Step.chain .le rawSteps_4 raw_4 = Step.chain .eq [] source_4 := by
  cbv

set_option maxHeartbeats 932000 in
set_option cbv.maxSteps 1430000 in
set_option maxRecDepth 10650 in
/-- The steps from exported functions to the canonical ones, evaluated, and the names that each calls. -/
theorem raw_steps_3 :
    Step.chain .le rawSteps_5 raw_5 = Step.chain .eq [] source_5 := by
  cbv

set_option maxHeartbeats 1672000 in
set_option cbv.maxSteps 3280000 in
set_option maxRecDepth 19900 in
/-- The steps from exported functions to the canonical ones, evaluated, and the names that each calls. -/
theorem raw_steps_4 :
    Step.chain .ub rawSteps_6 raw_6 = Step.chain .eq rawBack_6 source_6 ∧
    (Step.chain .eq rawBack_6 source_6).isSome = true := by
  refine ⟨?_, ?_⟩ <;> cbv

set_option maxHeartbeats 1164000 in
set_option cbv.maxSteps 2010000 in
set_option maxRecDepth 13550 in
/-- The steps from exported functions to the canonical ones, evaluated, and the names that each calls. -/
theorem raw_steps_5 :
    Step.chain .le rawSteps_7 raw_7 = Step.chain .eq [] source_7 ∧
    Step.chain .le rawSteps_8 raw_8 = Step.chain .eq [] source_8 ∧
    Walk.everyBody (callsTo false []) source_9.body.toList = true ∧
    Step.chain .le rawSteps_9 raw_9 = Step.chain .eq [] source_9 ∧
    Walk.everyBody (callsTo false []) raw_9.body.toList = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> cbv

set_option maxHeartbeats 988000 in
set_option cbv.maxSteps 1570000 in
set_option maxRecDepth 11350 in
/-- The steps from exported functions to the canonical ones, evaluated, and the names that each calls. -/
theorem raw_steps_6 :
    Step.chain .le rawSteps_10 raw_10 = Step.chain .eq [] source_10 := by
  cbv

theorem raw_bound_0 : Bound .eq raw_0 source_0 :=
  Step.bound_of_chain _ _ raw_steps_0.2.1 rfl

theorem raw_bound_1 : Bound .eq raw_1 source_1 :=
  Step.bound_of_chain _ _ raw_steps_0.2.2.2.2.1 rfl

theorem raw_bound_2 : Bound .le raw_2 source_2 :=
  Step.bound_of_chain _ _ raw_steps_0.2.2.2.2.2.2 rfl

theorem raw_bound_3 : Bound .le raw_3 source_3 :=
  Step.bound_of_chain _ _ raw_steps_1 rfl

theorem raw_bound_4 : Bound .le raw_4 source_4 :=
  Step.bound_of_chain _ _ raw_steps_2 rfl

theorem raw_bound_5 : Bound .le raw_5 source_5 :=
  Step.bound_of_chain _ _ raw_steps_3 rfl

theorem raw_bound_6 : Bound .ub raw_6 source_6 :=
  Step.bound_of_chain _ _ raw_steps_4.1 raw_steps_4.2

theorem raw_bound_7 : Bound .le raw_7 source_7 :=
  Step.bound_of_chain _ _ raw_steps_5.1 rfl

theorem raw_bound_8 : Bound .le raw_8 source_8 :=
  Step.bound_of_chain _ _ raw_steps_5.2.1 rfl

theorem raw_bound_9 : Bound .le raw_9 source_9 :=
  Step.bound_of_chain _ _ raw_steps_5.2.2.2.1 rfl

theorem raw_bound_10 : Bound .le raw_10 source_10 :=
  Step.bound_of_chain _ _ raw_steps_6 rfl

theorem rawRefs : _root_.Air2Lean.Eval.refs program.funcs = _root_.Air2Lean.Eval.refs rawProgram.funcs :=
  refs_of_shells rawShells

-- The exported program's step policy.
theorem rawPolicies_row_0 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_0
    ⟨15, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_1 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_1
    ⟨9, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_2 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_2
    ⟨2, true, true, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_3 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_3
    ⟨3, true, true, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_4 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_4
    ⟨7, true, true, false, false, [15, 9, 11, 11, 0, 0, 0], [3, 3], [15, 9, 11, 3, 11, 3, 0, 0, 0]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_5 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_5
    ⟨6, true, true, false, false, [13, 13, 0, 0, 0], [8, 8], [13, 8, 13, 8, 0, 0, 0]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_6 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_6
    ⟨10, true, true, false, false, [9, 14, 0, 0], [2], [9, 14, 2, 16, 0, 0]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_7 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_7
    ⟨1, true, true, false, false, [13, 13, 0, 0, 0], [8, 8], [13, 8, 13, 8, 0, 0, 0]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_8 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_8
    ⟨5, true, true, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_9 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_9
    ⟨8, true, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_10 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_10
    ⟨4, true, true, false, false, [9, 12, 12, 0, 0, 0], [5, 5], [9, 12, 5, 12, 5, 0, 0, 0]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_all : _root_.Air2Lean.Eval.Rows policies_codes (_root_.Air2Lean.Eval.refs program.funcs) rawProgram.funcs.toList policies_rows :=
  ⟨rawPolicies_row_0, rawPolicies_row_1, rawPolicies_row_2, rawPolicies_row_3, rawPolicies_row_4, rawPolicies_row_5, rawPolicies_row_6, rawPolicies_row_7, rawPolicies_row_8, rawPolicies_row_9, rawPolicies_row_10, trivial⟩

theorem rawPolicies : rawProgram.tickPolicies =
    #[("atomic.Value(threads.Phase).init", { loop := false, entry := false, frame := false }),
      ("atomic.Value(u32).init", { loop := false, entry := false, frame := false }),
      ("threads.bump", { loop := true, entry := false, frame := false }),
      ("threads.claim", { loop := true, entry := false, frame := false }),
      ("threads.claimOnce", { loop := true, entry := false, frame := false }),
      ("threads.disjoint", { loop := true, entry := false, frame := false }),
      ("threads.parallelCounter", { loop := true, entry := false, frame := false }),
      ("threads.race", { loop := true, entry := false, frame := false }),
      ("threads.swapFlag", { loop := true, entry := false, frame := false }),
      ("threads.writeFlag", { loop := true, entry := false, frame := false }),
      ("threads.xchgRace", { loop := true, entry := false, frame := false })] :=
  _root_.Air2Lean.Eval.tickPolicies_of policies_order rawRefs rawPolicies_all
    (by decide +kernel) (by decide +kernel) rfl policies_table

theorem rawFuncs_names : (rawProgram.funcs.toList.map (·.name)).Nodup := names_of_shells rawShells policies_names

theorem rawLookup_0 : rawProgram.lookup "atomic.Value(threads.Phase).init" = some raw_0 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 0 rfl rfl
theorem rawTick_0 : rawProgram.tickPolicy "atomic.Value(threads.Phase).init" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 0 rfl
theorem rawLookup_1 : rawProgram.lookup "atomic.Value(u32).init" = some raw_1 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 1 rfl rfl
theorem rawTick_1 : rawProgram.tickPolicy "atomic.Value(u32).init" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 1 rfl
theorem rawLookup_2 : rawProgram.lookup "threads.bump" = some raw_2 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 2 rfl rfl
theorem rawTick_2 : rawProgram.tickPolicy "threads.bump" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 2 rfl
theorem rawLookup_3 : rawProgram.lookup "threads.claim" = some raw_3 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 3 rfl rfl
theorem rawTick_3 : rawProgram.tickPolicy "threads.claim" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 3 rfl
theorem rawLookup_4 : rawProgram.lookup "threads.claimOnce" = some raw_4 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 4 rfl rfl
theorem rawTick_4 : rawProgram.tickPolicy "threads.claimOnce" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 4 rfl
theorem rawLookup_5 : rawProgram.lookup "threads.disjoint" = some raw_5 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 5 rfl rfl
theorem rawTick_5 : rawProgram.tickPolicy "threads.disjoint" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 5 rfl
theorem rawLookup_6 : rawProgram.lookup "threads.parallelCounter" = some raw_6 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 6 rfl rfl
theorem rawTick_6 : rawProgram.tickPolicy "threads.parallelCounter" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 6 rfl
theorem rawLookup_7 : rawProgram.lookup "threads.race" = some raw_7 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 7 rfl rfl
theorem rawTick_7 : rawProgram.tickPolicy "threads.race" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 7 rfl
theorem rawLookup_8 : rawProgram.lookup "threads.swapFlag" = some raw_8 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 8 rfl rfl
theorem rawTick_8 : rawProgram.tickPolicy "threads.swapFlag" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 8 rfl
theorem rawLookup_9 : rawProgram.lookup "threads.writeFlag" = some raw_9 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 9 rfl rfl
theorem rawTick_9 : rawProgram.tickPolicy "threads.writeFlag" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 9 rfl
theorem rawLookup_10 : rawProgram.lookup "threads.xchgRace" = some raw_10 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 10 rfl rfl
theorem rawTick_10 : rawProgram.tickPolicy "threads.xchgRace" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 10 rfl

def rawNames_eq : Table := ["atomic.Value(threads.Phase).init", "atomic.Value(u32).init"]

def rawCalled_eq : Table := rawNames_eq

set_option maxHeartbeats 400000 in
theorem raw_run_eq {n : String} (hn : n ∈ rawNames_eq) (args : List Value) :
    (run rawProgram n args) = (run program n args) :=
  have h : Linked .eq rawProgram program rawNames_eq := ⟨⟨raw_0, source_0, rawLookup_0, lookup_atomic_Value_threads_Phase_init, raw_bound_0.mono (by decide)⟩, ⟨⟨raw_1, source_1, rawLookup_1, lookup_atomic_Value_u32_init, raw_bound_1.mono (by decide)⟩, trivial⟩⟩
  run_linked (r := .eq) (called := rawCalled_eq) h rawAlike (samePolicy_of ⟨rawTick_0.trans tick_atomic_Value_threads_Phase_init.symm, ⟨rawTick_1.trans tick_atomic_Value_u32_init.symm, trivial⟩⟩)
    (closed_of_calls ⟨⟨raw_0, false, _, rawLookup_0, raw_steps_0.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_1, false, _, rawLookup_1, raw_steps_0.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, trivial⟩⟩)
    (closed_of_calls ⟨⟨source_0, false, _, lookup_atomic_Value_threads_Phase_init, raw_steps_0.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_1, false, _, lookup_atomic_Value_u32_init, raw_steps_0.2.2.2.1, .inl rfl, by decide +kernel⟩, trivial⟩⟩)
    (fun _ h => .inl h) hn args

def rawNames_le : Table := ["atomic.Value(threads.Phase).init", "atomic.Value(u32).init", "threads.writeFlag"]

def rawCalled_le : Table := rawNames_le

set_option maxHeartbeats 400000 in
theorem raw_run_le {n : String} (hn : n ∈ rawNames_le) (args : List Value) :
    RlM .le (run rawProgram n args) (run program n args) :=
  have h : Linked .le rawProgram program rawNames_le := ⟨⟨raw_0, source_0, rawLookup_0, lookup_atomic_Value_threads_Phase_init, raw_bound_0.mono (by decide)⟩, ⟨⟨raw_1, source_1, rawLookup_1, lookup_atomic_Value_u32_init, raw_bound_1.mono (by decide)⟩, ⟨⟨raw_9, source_9, rawLookup_9, lookup_writeFlag, raw_bound_9.mono (by decide)⟩, trivial⟩⟩⟩
  run_linked (r := .le) (called := rawCalled_le) h rawAlike (samePolicy_of ⟨rawTick_0.trans tick_atomic_Value_threads_Phase_init.symm, ⟨rawTick_1.trans tick_atomic_Value_u32_init.symm, ⟨rawTick_9.trans tick_writeFlag.symm, trivial⟩⟩⟩)
    (closed_of_calls ⟨⟨raw_0, false, _, rawLookup_0, raw_steps_0.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_1, false, _, rawLookup_1, raw_steps_0.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_9, false, _, rawLookup_9, raw_steps_5.2.2.2.2, .inl rfl, by decide +kernel⟩, trivial⟩⟩⟩)
    (closed_of_calls ⟨⟨source_0, false, _, lookup_atomic_Value_threads_Phase_init, raw_steps_0.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_1, false, _, lookup_atomic_Value_u32_init, raw_steps_0.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_9, false, _, lookup_writeFlag, raw_steps_5.2.2.1, .inl rfl, by decide +kernel⟩, trivial⟩⟩⟩)
    (fun _ h => .inl h) hn args

set_option maxHeartbeats 400000 in
theorem rawClosedTable : Closed program table (table ++ []) = true :=
  closed_of_calls ⟨⟨source_0, false, _, lookup_atomic_Value_threads_Phase_init, raw_steps_0.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_1, false, _, lookup_atomic_Value_u32_init, raw_steps_0.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_9, false, _, lookup_writeFlag, raw_steps_5.2.2.1, .inl rfl, by decide +kernel⟩, trivial⟩⟩⟩

/-- `atomic.Value(threads.Phase).init`, as exported. -/
theorem atomic_Value_threads_Phase_init_raw (p0 : enum_threads'Phase) (m : Zig.Mem) :
    (run rawProgram "atomic.Value(threads.Phase).init" [(Value.int false 32 (enum_threads'Phase.bits p0))]).run m =
      (fun v => ((struct_atomic'Value!40!threads'Phase!41!.enc v), m)) <$> Threads.atomic_Value_threads_Phase_init p0 := by
  have h : (run program "atomic.Value(threads.Phase).init" [(Value.int false 32 (enum_threads'Phase.bits p0))]).run m =
      (fun v => ((struct_atomic'Value!40!threads'Phase!41!.enc v), m)) <$> Threads.atomic_Value_threads_Phase_init p0 := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact atomic_Value_threads_Phase_init_run p0 m
  rw [raw_run_eq (n := "atomic.Value(threads.Phase).init") (by decide) [(Value.int false 32 (enum_threads'Phase.bits p0))]]
  exact h

/-- `atomic.Value(u32).init`, as exported. -/
theorem atomic_Value_u32_init_raw (p0 : BitVec 32) (m : Zig.Mem) :
    (run rawProgram "atomic.Value(u32).init" [(Value.int false 32 p0)]).run m =
      (fun v => ((struct_atomic'Value!40!u32!41!.enc v), m)) <$> Threads.atomic_Value_u32_init p0 := by
  have h : (run program "atomic.Value(u32).init" [(Value.int false 32 p0)]).run m =
      (fun v => ((struct_atomic'Value!40!u32!41!.enc v), m)) <$> Threads.atomic_Value_u32_init p0 := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact atomic_Value_u32_init_run p0 m
  rw [raw_run_eq (n := "atomic.Value(u32).init") (by decide) [(Value.int false 32 p0)]]
  exact h

/-- `threads.writeFlag`, as exported. -/
theorem writeFlag_raw (p0 : Zig.Ptr) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((run rawProgram "threads.writeFlag" [(Value.ptr p0)]).run m)
      ((fun r => (Value.void, r.2)) <$> (Threads.writeFlag p0).run m) := by
  have h : (run program "threads.writeFlag" [(Value.ptr p0)]).run m =
      (fun r => (Value.void, r.2)) <$> (Threads.writeFlag p0).run m := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact writeFlag_run p0 m
  have hr := RlM.le_at (raw_run_le (n := "threads.writeFlag") (by decide) [(Value.ptr p0)]) m
  exact h ▸ hr

instance : Environment Threads.Tgt rawProgram := .empty (by decide +kernel)

theorem rawOpen : openCall Threads.Tgt program = openCall Threads.Tgt rawProgram :=
  openCall_of_shells rawShells rfl (.inl (by decide +kernel))

def rawTable_le : Table := ["atomic.Value(threads.Phase).init", "atomic.Value(u32).init", "threads.writeFlag"]

def rawConc_le : Table := ["threads.bump", "threads.claim", "threads.claimOnce", "threads.disjoint", "threads.race", "threads.swapFlag", "threads.xchgRace"]

set_option maxHeartbeats 400000 in
theorem raw_conc_le (n : String) (args : List Value) :
    RlM .le (runConc Threads.Tgt rawProgram rawTable_le rawConc_le n args) (runConc Threads.Tgt program table concTable n args) :=
  have h : Linked .le rawProgram program rawTable_le := ⟨⟨raw_0, source_0, rawLookup_0, lookup_atomic_Value_threads_Phase_init, raw_bound_0.mono (by decide)⟩, ⟨⟨raw_1, source_1, rawLookup_1, lookup_atomic_Value_u32_init, raw_bound_1.mono (by decide)⟩, ⟨⟨raw_9, source_9, rawLookup_9, lookup_writeFlag, raw_bound_9.mono (by decide)⟩, trivial⟩⟩⟩
  have hc : Linked .le rawProgram program rawConc_le := ⟨⟨raw_2, source_2, rawLookup_2, lookup_bump, raw_bound_2.mono (by decide)⟩, ⟨⟨raw_3, source_3, rawLookup_3, lookup_claim, raw_bound_3.mono (by decide)⟩, ⟨⟨raw_4, source_4, rawLookup_4, lookup_claimOnce, raw_bound_4.mono (by decide)⟩, ⟨⟨raw_5, source_5, rawLookup_5, lookup_disjoint, raw_bound_5.mono (by decide)⟩, ⟨⟨raw_7, source_7, rawLookup_7, lookup_race, raw_bound_7.mono (by decide)⟩, ⟨⟨raw_8, source_8, rawLookup_8, lookup_swapFlag, raw_bound_8.mono (by decide)⟩, ⟨⟨raw_10, source_10, rawLookup_10, lookup_xchgRace, raw_bound_10.mono (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩
  have hr := runConc_linked (r := .le) Threads.Tgt h rawAlike (samePolicy_of ⟨rawTick_0.trans tick_atomic_Value_threads_Phase_init.symm, ⟨rawTick_1.trans tick_atomic_Value_u32_init.symm, ⟨rawTick_9.trans tick_writeFlag.symm, trivial⟩⟩⟩) rawOpen
    hc (samePolicy_of ⟨rawTick_2.trans tick_bump.symm, ⟨rawTick_3.trans tick_claim.symm, ⟨rawTick_4.trans tick_claimOnce.symm, ⟨rawTick_5.trans tick_disjoint.symm, ⟨rawTick_7.trans tick_race.symm, ⟨rawTick_8.trans tick_swapFlag.symm, ⟨rawTick_10.trans tick_xchgRace.symm, trivial⟩⟩⟩⟩⟩⟩⟩) n args
  RlM.trans hr (RlM.of_le (by decide) (runConc_names_le (by decide) (by decide) (by decide) n args))

set_option maxHeartbeats 400000 in
theorem raw_conc_ub (n : String) (args : List Value) :
    RlM .ub (runConc Threads.Tgt rawProgram table concTable n args) (runConc Threads.Tgt program table concTable n args) :=
  have h : Linked .ub rawProgram program table := ⟨⟨raw_0, source_0, rawLookup_0, lookup_atomic_Value_threads_Phase_init, raw_bound_0.mono (by decide)⟩, ⟨⟨raw_1, source_1, rawLookup_1, lookup_atomic_Value_u32_init, raw_bound_1.mono (by decide)⟩, ⟨⟨raw_9, source_9, rawLookup_9, lookup_writeFlag, raw_bound_9.mono (by decide)⟩, trivial⟩⟩⟩
  have hc : Linked .ub rawProgram program concTable := ⟨⟨raw_2, source_2, rawLookup_2, lookup_bump, raw_bound_2.mono (by decide)⟩, ⟨⟨raw_3, source_3, rawLookup_3, lookup_claim, raw_bound_3.mono (by decide)⟩, ⟨⟨raw_4, source_4, rawLookup_4, lookup_claimOnce, raw_bound_4.mono (by decide)⟩, ⟨⟨raw_5, source_5, rawLookup_5, lookup_disjoint, raw_bound_5.mono (by decide)⟩, ⟨⟨raw_6, source_6, rawLookup_6, lookup_parallelCounter, raw_bound_6.mono (by decide)⟩, ⟨⟨raw_7, source_7, rawLookup_7, lookup_race, raw_bound_7.mono (by decide)⟩, ⟨⟨raw_8, source_8, rawLookup_8, lookup_swapFlag, raw_bound_8.mono (by decide)⟩, ⟨⟨raw_10, source_10, rawLookup_10, lookup_xchgRace, raw_bound_10.mono (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩
  have hr := runConc_linked (r := .ub) Threads.Tgt h rawAlike (samePolicy_of ⟨rawTick_0.trans tick_atomic_Value_threads_Phase_init.symm, ⟨rawTick_1.trans tick_atomic_Value_u32_init.symm, ⟨rawTick_9.trans tick_writeFlag.symm, trivial⟩⟩⟩) rawOpen
    hc (samePolicy_of ⟨rawTick_2.trans tick_bump.symm, ⟨rawTick_3.trans tick_claim.symm, ⟨rawTick_4.trans tick_claimOnce.symm, ⟨rawTick_5.trans tick_disjoint.symm, ⟨rawTick_6.trans tick_parallelCounter.symm, ⟨rawTick_7.trans tick_race.symm, ⟨rawTick_8.trans tick_swapFlag.symm, ⟨rawTick_10.trans tick_xchgRace.symm, trivial⟩⟩⟩⟩⟩⟩⟩⟩) n args
  hr

/-- `threads.bump`, as exported. -/
theorem bump_raw (p0 : Zig.Ptr) :
    Lean.Order.PartialOrder.rel (runConc Threads.Tgt rawProgram rawTable_le rawConc_le "threads.bump" [(Value.ptr p0)])
      ((fun _ => Value.void) <$> Threads.bump p0) :=
  RlM.trans (r := .le) (raw_conc_le "threads.bump" [(Value.ptr p0)])
    (RlM.of_eq (bump_run p0))

/-- `threads.claim`, as exported. -/
theorem claim_raw (p0 : Zig.Ptr) :
    Lean.Order.PartialOrder.rel (runConc Threads.Tgt rawProgram rawTable_le rawConc_le "threads.claim" [(Value.ptr p0)])
      ((fun _ => Value.void) <$> Threads.claim p0) :=
  RlM.trans (r := .le) (raw_conc_le "threads.claim" [(Value.ptr p0)])
    (RlM.of_eq (claim_run p0))

/-- `threads.claimOnce`, as exported. -/
theorem claimOnce_raw  :
    Lean.Order.PartialOrder.rel (runConc Threads.Tgt rawProgram rawTable_le rawConc_le "threads.claimOnce" [])
      ((fun v => (Value.ofExcept (fun x => (Value.int false 32 x)) v)) <$> Threads.claimOnce ) :=
  RlM.trans (r := .le) (raw_conc_le "threads.claimOnce" [])
    (RlM.of_le (by decide) (claimOnce_sound ))

/-- `threads.disjoint`, as exported. -/
theorem disjoint_raw (p0 : BitVec 32) (p1 : BitVec 32) :
    Lean.Order.PartialOrder.rel (runConc Threads.Tgt rawProgram rawTable_le rawConc_le "threads.disjoint" [(Value.int false 32 p0), (Value.int false 32 p1)])
      ((fun v => (Value.ofExcept (fun x => (Value.int false 32 x)) v)) <$> Threads.disjoint p0 p1) :=
  RlM.trans (r := .le) (raw_conc_le "threads.disjoint" [(Value.int false 32 p0), (Value.int false 32 p1)])
    (RlM.of_eq (disjoint_run p0 p1))

/-- `threads.parallelCounter`, as exported. -/
theorem parallelCounter_raw (p0 : BitVec 32) :
    UbM (runConc Threads.Tgt rawProgram table concTable "threads.parallelCounter" [(Value.int false 32 p0)])
      ((fun v => (Value.ofExcept (fun x => (Value.int false 32 x)) v)) <$> Threads.parallelCounter p0) :=
  RlM.trans (r := .ub) (raw_conc_ub "threads.parallelCounter" [(Value.int false 32 p0)])
    (RlM.of_le (by decide) (parallelCounter_sound p0))

/-- `threads.race`, as exported. -/
theorem race_raw (p0 : BitVec 32) (p1 : BitVec 32) :
    Lean.Order.PartialOrder.rel (runConc Threads.Tgt rawProgram rawTable_le rawConc_le "threads.race" [(Value.int false 32 p0), (Value.int false 32 p1)])
      ((fun v => (Value.ofExcept (fun x => (Value.int false 32 x)) v)) <$> Threads.race p0 p1) :=
  RlM.trans (r := .le) (raw_conc_le "threads.race" [(Value.int false 32 p0), (Value.int false 32 p1)])
    (RlM.of_eq (race_run p0 p1))

/-- `threads.swapFlag`, as exported. -/
theorem swapFlag_raw (p0 : Zig.Ptr) :
    Lean.Order.PartialOrder.rel (runConc Threads.Tgt rawProgram rawTable_le rawConc_le "threads.swapFlag" [(Value.ptr p0)])
      ((fun _ => Value.void) <$> Threads.swapFlag p0) :=
  RlM.trans (r := .le) (raw_conc_le "threads.swapFlag" [(Value.ptr p0)])
    (RlM.of_eq (swapFlag_run p0))

/-- `threads.xchgRace`, as exported. -/
theorem xchgRace_raw (p0 : BitVec 32) (p1 : BitVec 32) :
    Lean.Order.PartialOrder.rel (runConc Threads.Tgt rawProgram rawTable_le rawConc_le "threads.xchgRace" [(Value.int false 32 p0), (Value.int false 32 p1)])
      ((fun v => (Value.ofExcept (fun x => (Value.int false 32 x)) v)) <$> Threads.xchgRace p0 p1) :=
  RlM.trans (r := .le) (raw_conc_le "threads.xchgRace" [(Value.int false 32 p0), (Value.int false 32 p1)])
    (RlM.of_le (by decide) (xchgRace_sound p0 p1))

end Threads.AirCert
