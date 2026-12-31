-- air2lean AIR semantics certificate (docs/air-semantics.md). Generated; do not edit.
import Air2Lean.SemCallers
import Air2Lean.SemLocals
import Air2Lean.CertEquations
import Air2Lean.PolicyTable
import Air2Lean.CertCallees
import Air2Lean.CertAnswers
import Air2Lean.SemNames
import Air2Lean.SemStruct
import Air2Lean.SemArray
import Proofs.Slices.Gen

set_option linter.unusedSimpArgs false

noncomputable section

namespace Slices.AirCert

open Air2Lean Air2Lean.Sem

/-! Certified: `slices.at`, `slices.bump`, `slices.bumpAt`, `slices.clear`, `slices.colorName`, `slices.copy`, `slices.copyWithin`, `slices.factorial`, `slices.failName`, `slices.fill`, `slices.indexOfScalar`, `slices.lenOr`, `slices.localArr`, `slices.prevItem`, `slices.second`, `slices.sentinelArr`, `slices.subZ`, `slices.sumMid`, `slices.sumSlice`, `slices.sumZ`, `slices.total`

Outside the certificate fragment:

* `slices.reverse`: inst 10: a register local set late in a function with a loop

The Canon rewrites that fired on each function (`Raw.canonicalizeTraced`); a certificate
is over the canonical AIR, so they are trusted (docs/air-semantics.md §Canonicalization), but not
by a theorem about an exported function (`_raw`).
A rewrite is not listed where its actual input and output are natively bound (TRU-02) to a
generic theorem (`CanonCertificate.bound`, whose theorems docs/air-semantics.md
§Canonicalization lists); that binding is per function, and the program-level renaming
stays trusted:

* `slices.at` trusted-Canon: none
* `slices.bump` trusted-Canon: none
* `slices.bumpAt` trusted-Canon: none
* `slices.clear` trusted-Canon: none
* `slices.colorName` trusted-Canon: none
* `slices.copy` trusted-Canon: none
* `slices.copyWithin` trusted-Canon: none
* `slices.factorial` trusted-Canon: none
* `slices.failName` trusted-Canon: none
* `slices.fill` trusted-Canon: none
* `slices.indexOfScalar` trusted-Canon: none
* `slices.lenOr` trusted-Canon: none
* `slices.localArr` trusted-Canon: none
* `slices.prevItem` trusted-Canon: none
* `slices.reverse` trusted-Canon: none
* `slices.second` trusted-Canon: none
* `slices.sentinelArr` trusted-Canon: none
* `slices.subZ` trusted-Canon: none
* `slices.sumMid` trusted-Canon: none
* `slices.sumSlice` trusted-Canon: none
* `slices.sumZ` trusted-Canon: none
* `slices.total` trusted-Canon: none

The rewrites below are bound only up to `≼` (`CanonCertificate.boundRel`). A run that
is neither stuck nor illegal before the rewrite has the same outcome after it. A claim
of no illegal behaviour must still treat these rewrites as trusted.

* `slices.at` ub-refined-Canon: itemReads
* `slices.bumpAt` ub-refined-Canon: itemReads
* `slices.indexOfScalar` ub-refined-Canon: itemReads
* `slices.localArr` ub-refined-Canon: itemReads
* `slices.prevItem` ub-refined-Canon: itemReads
* `slices.reverse` ub-refined-Canon: itemReads
* `slices.second` ub-refined-Canon: itemReads
* `slices.sentinelArr` ub-refined-Canon: itemReads
* `slices.sumZ` ub-refined-Canon: itemReads
-/

noncomputable def source_0 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_17_1
"x86_64"
"linux"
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
"64bit"
(@_root_.List.cons
@_root_.String
"adx"
(@_root_.List.cons
@_root_.String
"aes"
(@_root_.List.cons
@_root_.String
"allow_light_256_bit"
(@_root_.List.cons
@_root_.String
"avx"
(@_root_.List.cons
@_root_.String
"avx2"
(@_root_.List.cons
@_root_.String
"avx512bf16"
(@_root_.List.cons
@_root_.String
"avx512bitalg"
(@_root_.List.cons
@_root_.String
"avx512bw"
(@_root_.List.cons
@_root_.String
"avx512cd"
(@_root_.List.cons
@_root_.String
"avx512dq"
(@_root_.List.cons
@_root_.String
"avx512f"
(@_root_.List.cons
@_root_.String
"avx512ifma"
(@_root_.List.cons
@_root_.String
"avx512vbmi"
(@_root_.List.cons
@_root_.String
"avx512vbmi2"
(@_root_.List.cons
@_root_.String
"avx512vl"
(@_root_.List.cons
@_root_.String
"avx512vnni"
(@_root_.List.cons
@_root_.String
"avx512vpopcntdq"
(@_root_.List.cons
@_root_.String
"bmi"
(@_root_.List.cons
@_root_.String
"bmi2"
(@_root_.List.cons
@_root_.String
"branchfusion"
(@_root_.List.cons
@_root_.String
"clflushopt"
(@_root_.List.cons
@_root_.String
"clwb"
(@_root_.List.cons
@_root_.String
"clzero"
(@_root_.List.cons
@_root_.String
"cmov"
(@_root_.List.cons
@_root_.String
"crc32"
(@_root_.List.cons
@_root_.String
"cx16"
(@_root_.List.cons
@_root_.String
"cx8"
(@_root_.List.cons
@_root_.String
"f16c"
(@_root_.List.cons
@_root_.String
"fast_15bytenop"
(@_root_.List.cons
@_root_.String
"fast_bextr"
(@_root_.List.cons
@_root_.String
"fast_dpwssd"
(@_root_.List.cons
@_root_.String
"fast_imm16"
(@_root_.List.cons
@_root_.String
"fast_lzcnt"
(@_root_.List.cons
@_root_.String
"fast_movbe"
(@_root_.List.cons
@_root_.String
"fast_scalar_fsqrt"
(@_root_.List.cons
@_root_.String
"fast_scalar_shift_masks"
(@_root_.List.cons
@_root_.String
"fast_variable_perlane_shuffle"
(@_root_.List.cons
@_root_.String
"fast_vector_fsqrt"
(@_root_.List.cons
@_root_.String
"fma"
(@_root_.List.cons
@_root_.String
"fsgsbase"
(@_root_.List.cons
@_root_.String
"fsrm"
(@_root_.List.cons
@_root_.String
"fxsr"
(@_root_.List.cons
@_root_.String
"gfni"
(@_root_.List.cons
@_root_.String
"idivq_to_divl"
(@_root_.List.cons
@_root_.String
"invpcid"
(@_root_.List.cons
@_root_.String
"lzcnt"
(@_root_.List.cons
@_root_.String
"macrofusion"
(@_root_.List.cons
@_root_.String
"mmx"
(@_root_.List.cons
@_root_.String
"movbe"
(@_root_.List.cons
@_root_.String
"mwaitx"
(@_root_.List.cons
@_root_.String
"nopl"
(@_root_.List.cons
@_root_.String
"pclmul"
(@_root_.List.cons
@_root_.String
"pku"
(@_root_.List.cons
@_root_.String
"popcnt"
(@_root_.List.cons
@_root_.String
"prfchw"
(@_root_.List.cons
@_root_.String
"rdpid"
(@_root_.List.cons
@_root_.String
"rdpru"
(@_root_.List.cons
@_root_.String
"rdrnd"
(@_root_.List.cons
@_root_.String
"rdseed"
(@_root_.List.cons
@_root_.String
"sahf"
(@_root_.List.cons
@_root_.String
"sbb_dep_breaking"
(@_root_.List.cons
@_root_.String
"sha"
(@_root_.List.cons
@_root_.String
"shstk"
(@_root_.List.cons
@_root_.String
"smap"
(@_root_.List.cons
@_root_.String
"smep"
(@_root_.List.cons
@_root_.String
"sse"
(@_root_.List.cons
@_root_.String
"sse2"
(@_root_.List.cons
@_root_.String
"sse3"
(@_root_.List.cons
@_root_.String
"sse4_1"
(@_root_.List.cons
@_root_.String
"sse4_2"
(@_root_.List.cons
@_root_.String
"sse4a"
(@_root_.List.cons
@_root_.String
"ssse3"
(@_root_.List.cons
@_root_.String
"vaes"
(@_root_.List.cons
@_root_.String
"vpclmulqdq"
(@_root_.List.cons
@_root_.String
"vzeroupper"
(@_root_.List.cons
@_root_.String
"wbnoinvd"
(@_root_.List.cons
@_root_.String
"x87"
(@_root_.List.cons
@_root_.String
"xsave"
(@_root_.List.cons
@_root_.String
"xsavec"
(@_root_.List.cons
@_root_.String
"xsaveopt"
(@_root_.List.cons
@_root_.String
"xsaves"
(@_root_.List.nil
@_root_.String))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
(@_root_.Option.some
@_root_.Bool
@_root_.Bool.false)
@_root_.Air2Lean.FloatSemantics.ieee)
"slices.at"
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.List.nil
@_root_.Nat))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.ptrElemVal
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Ty
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"many"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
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
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.noreturn
(@_root_.List.nil
@_root_.Air2Lean.Ty))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Layout
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.nil
@_root_.Air2Lean.Layout))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Global
(@_root_.List.nil
@_root_.Air2Lean.Global))
(@_root_.List.toArray
@_root_.Air2Lean.Identity.Record
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"slices.at"
(@_root_.Option.some
@_root_.String
"root")
"slices.at"
(@_root_.Option.none
@_root_.String))
(@_root_.List.nil
@_root_.Air2Lean.Identity.Record)))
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
"linux"
(@_root_.Option.some
@_root_.String
"[\"0.17.1\",\"x86_64-linux.5.10...7.2-gnu.2.31\",\"gnu\",\"znver4\",[\"64bit\",\"adx\",\"aes\",\"allow_light_256_bit\",\"avx\",\"avx2\",\"avx512bf16\",\"avx512bitalg\",\"avx512bw\",\"avx512cd\",\"avx512dq\",\"avx512f\",\"avx512ifma\",\"avx512vbmi\",\"avx512vbmi2\",\"avx512vl\",\"avx512vnni\",\"avx512vpopcntdq\",\"bmi\",\"bmi2\",\"branchfusion\",\"clflushopt\",\"clwb\",\"clzero\",\"cmov\",\"crc32\",\"cx16\",\"cx8\",\"f16c\",\"fast_15bytenop\",\"fast_bextr\",\"fast_dpwssd\",\"fast_imm16\",\"fast_lzcnt\",\"fast_movbe\",\"fast_scalar_fsqrt\",\"fast_scalar_shift_masks\",\"fast_variable_perlane_shuffle\",\"fast_vector_fsqrt\",\"fma\",\"fsgsbase\",\"fsrm\",\"fxsr\",\"gfni\",\"idivq_to_divl\",\"invpcid\",\"lzcnt\",\"macrofusion\",\"mmx\",\"movbe\",\"mwaitx\",\"nopl\",\"pclmul\",\"pku\",\"popcnt\",\"prfchw\",\"rdpid\",\"rdpru\",\"rdrnd\",\"rdseed\",\"sahf\",\"sbb_dep_breaking\",\"sha\",\"shstk\",\"smap\",\"smep\",\"sse\",\"sse2\",\"sse3\",\"sse4_1\",\"sse4_2\",\"sse4a\",\"ssse3\",\"vaes\",\"vpclmulqdq\",\"vzeroupper\",\"wbnoinvd\",\"x87\",\"xsave\",\"xsavec\",\"xsaveopt\",\"xsaves\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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
(@_root_.Air2Lean.NameBlocks.mk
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
"slices.Color"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat))))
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
"Empty"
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
"TooLong"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))))))

noncomputable def source_1 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_17_1
"x86_64"
"linux"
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
"64bit"
(@_root_.List.cons
@_root_.String
"adx"
(@_root_.List.cons
@_root_.String
"aes"
(@_root_.List.cons
@_root_.String
"allow_light_256_bit"
(@_root_.List.cons
@_root_.String
"avx"
(@_root_.List.cons
@_root_.String
"avx2"
(@_root_.List.cons
@_root_.String
"avx512bf16"
(@_root_.List.cons
@_root_.String
"avx512bitalg"
(@_root_.List.cons
@_root_.String
"avx512bw"
(@_root_.List.cons
@_root_.String
"avx512cd"
(@_root_.List.cons
@_root_.String
"avx512dq"
(@_root_.List.cons
@_root_.String
"avx512f"
(@_root_.List.cons
@_root_.String
"avx512ifma"
(@_root_.List.cons
@_root_.String
"avx512vbmi"
(@_root_.List.cons
@_root_.String
"avx512vbmi2"
(@_root_.List.cons
@_root_.String
"avx512vl"
(@_root_.List.cons
@_root_.String
"avx512vnni"
(@_root_.List.cons
@_root_.String
"avx512vpopcntdq"
(@_root_.List.cons
@_root_.String
"bmi"
(@_root_.List.cons
@_root_.String
"bmi2"
(@_root_.List.cons
@_root_.String
"branchfusion"
(@_root_.List.cons
@_root_.String
"clflushopt"
(@_root_.List.cons
@_root_.String
"clwb"
(@_root_.List.cons
@_root_.String
"clzero"
(@_root_.List.cons
@_root_.String
"cmov"
(@_root_.List.cons
@_root_.String
"crc32"
(@_root_.List.cons
@_root_.String
"cx16"
(@_root_.List.cons
@_root_.String
"cx8"
(@_root_.List.cons
@_root_.String
"f16c"
(@_root_.List.cons
@_root_.String
"fast_15bytenop"
(@_root_.List.cons
@_root_.String
"fast_bextr"
(@_root_.List.cons
@_root_.String
"fast_dpwssd"
(@_root_.List.cons
@_root_.String
"fast_imm16"
(@_root_.List.cons
@_root_.String
"fast_lzcnt"
(@_root_.List.cons
@_root_.String
"fast_movbe"
(@_root_.List.cons
@_root_.String
"fast_scalar_fsqrt"
(@_root_.List.cons
@_root_.String
"fast_scalar_shift_masks"
(@_root_.List.cons
@_root_.String
"fast_variable_perlane_shuffle"
(@_root_.List.cons
@_root_.String
"fast_vector_fsqrt"
(@_root_.List.cons
@_root_.String
"fma"
(@_root_.List.cons
@_root_.String
"fsgsbase"
(@_root_.List.cons
@_root_.String
"fsrm"
(@_root_.List.cons
@_root_.String
"fxsr"
(@_root_.List.cons
@_root_.String
"gfni"
(@_root_.List.cons
@_root_.String
"idivq_to_divl"
(@_root_.List.cons
@_root_.String
"invpcid"
(@_root_.List.cons
@_root_.String
"lzcnt"
(@_root_.List.cons
@_root_.String
"macrofusion"
(@_root_.List.cons
@_root_.String
"mmx"
(@_root_.List.cons
@_root_.String
"movbe"
(@_root_.List.cons
@_root_.String
"mwaitx"
(@_root_.List.cons
@_root_.String
"nopl"
(@_root_.List.cons
@_root_.String
"pclmul"
(@_root_.List.cons
@_root_.String
"pku"
(@_root_.List.cons
@_root_.String
"popcnt"
(@_root_.List.cons
@_root_.String
"prfchw"
(@_root_.List.cons
@_root_.String
"rdpid"
(@_root_.List.cons
@_root_.String
"rdpru"
(@_root_.List.cons
@_root_.String
"rdrnd"
(@_root_.List.cons
@_root_.String
"rdseed"
(@_root_.List.cons
@_root_.String
"sahf"
(@_root_.List.cons
@_root_.String
"sbb_dep_breaking"
(@_root_.List.cons
@_root_.String
"sha"
(@_root_.List.cons
@_root_.String
"shstk"
(@_root_.List.cons
@_root_.String
"smap"
(@_root_.List.cons
@_root_.String
"smep"
(@_root_.List.cons
@_root_.String
"sse"
(@_root_.List.cons
@_root_.String
"sse2"
(@_root_.List.cons
@_root_.String
"sse3"
(@_root_.List.cons
@_root_.String
"sse4_1"
(@_root_.List.cons
@_root_.String
"sse4_2"
(@_root_.List.cons
@_root_.String
"sse4a"
(@_root_.List.cons
@_root_.String
"ssse3"
(@_root_.List.cons
@_root_.String
"vaes"
(@_root_.List.cons
@_root_.String
"vpclmulqdq"
(@_root_.List.cons
@_root_.String
"vzeroupper"
(@_root_.List.cons
@_root_.String
"wbnoinvd"
(@_root_.List.cons
@_root_.String
"x87"
(@_root_.List.cons
@_root_.String
"xsave"
(@_root_.List.cons
@_root_.String
"xsavec"
(@_root_.List.cons
@_root_.String
"xsaveopt"
(@_root_.List.cons
@_root_.String
"xsaves"
(@_root_.List.nil
@_root_.String))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
(@_root_.Option.some
@_root_.Bool
@_root_.Bool.false)
@_root_.Air2Lean.FloatSemantics.ieee)
"slices.bump"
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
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
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.load
(@_root_.Air2Lean.Val.ptrConst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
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
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.arith
@_root_.Air2Lean.ArithOp.add
@_root_.Air2Lean.Mode.checked
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.ptrConst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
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
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.load
(@_root_.Air2Lean.Val.ptrConst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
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
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))))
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
@_root_.Air2Lean.Ty.noreturn
(@_root_.List.nil
@_root_.Air2Lean.Ty))))))
(@_root_.List.toArray
@_root_.Air2Lean.Layout
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.nil
@_root_.Air2Lean.Layout))))))
(@_root_.List.toArray
@_root_.Air2Lean.Global
(@_root_.List.cons
@_root_.Air2Lean.Global
(@_root_.Air2Lean.Global.mk
(@_root_.Option.some
@_root_.String
"slices.counter")
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.Option.some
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
(nat_lit 0)))))
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.Option.none
@_root_.Nat)
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))
(@_root_.List.nil
@_root_.Air2Lean.Global)))
(@_root_.List.toArray
@_root_.Air2Lean.Identity.Record
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"slices.bump"
(@_root_.Option.some
@_root_.String
"root")
"slices.bump"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"slices.counter"
(@_root_.Option.some
@_root_.String
"root")
"slices.counter"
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
"linux"
(@_root_.Option.some
@_root_.String
"[\"0.17.1\",\"x86_64-linux.5.10...7.2-gnu.2.31\",\"gnu\",\"znver4\",[\"64bit\",\"adx\",\"aes\",\"allow_light_256_bit\",\"avx\",\"avx2\",\"avx512bf16\",\"avx512bitalg\",\"avx512bw\",\"avx512cd\",\"avx512dq\",\"avx512f\",\"avx512ifma\",\"avx512vbmi\",\"avx512vbmi2\",\"avx512vl\",\"avx512vnni\",\"avx512vpopcntdq\",\"bmi\",\"bmi2\",\"branchfusion\",\"clflushopt\",\"clwb\",\"clzero\",\"cmov\",\"crc32\",\"cx16\",\"cx8\",\"f16c\",\"fast_15bytenop\",\"fast_bextr\",\"fast_dpwssd\",\"fast_imm16\",\"fast_lzcnt\",\"fast_movbe\",\"fast_scalar_fsqrt\",\"fast_scalar_shift_masks\",\"fast_variable_perlane_shuffle\",\"fast_vector_fsqrt\",\"fma\",\"fsgsbase\",\"fsrm\",\"fxsr\",\"gfni\",\"idivq_to_divl\",\"invpcid\",\"lzcnt\",\"macrofusion\",\"mmx\",\"movbe\",\"mwaitx\",\"nopl\",\"pclmul\",\"pku\",\"popcnt\",\"prfchw\",\"rdpid\",\"rdpru\",\"rdrnd\",\"rdseed\",\"sahf\",\"sbb_dep_breaking\",\"sha\",\"shstk\",\"smap\",\"smep\",\"sse\",\"sse2\",\"sse3\",\"sse4_1\",\"sse4_2\",\"sse4a\",\"ssse3\",\"vaes\",\"vpclmulqdq\",\"vzeroupper\",\"wbnoinvd\",\"x87\",\"xsave\",\"xsavec\",\"xsaveopt\",\"xsaves\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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
(@_root_.Air2Lean.NameBlocks.mk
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
"slices.Color"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat))))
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
"Empty"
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
"TooLong"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))))))

noncomputable def source_2 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_17_1
"x86_64"
"linux"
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
"64bit"
(@_root_.List.cons
@_root_.String
"adx"
(@_root_.List.cons
@_root_.String
"aes"
(@_root_.List.cons
@_root_.String
"allow_light_256_bit"
(@_root_.List.cons
@_root_.String
"avx"
(@_root_.List.cons
@_root_.String
"avx2"
(@_root_.List.cons
@_root_.String
"avx512bf16"
(@_root_.List.cons
@_root_.String
"avx512bitalg"
(@_root_.List.cons
@_root_.String
"avx512bw"
(@_root_.List.cons
@_root_.String
"avx512cd"
(@_root_.List.cons
@_root_.String
"avx512dq"
(@_root_.List.cons
@_root_.String
"avx512f"
(@_root_.List.cons
@_root_.String
"avx512ifma"
(@_root_.List.cons
@_root_.String
"avx512vbmi"
(@_root_.List.cons
@_root_.String
"avx512vbmi2"
(@_root_.List.cons
@_root_.String
"avx512vl"
(@_root_.List.cons
@_root_.String
"avx512vnni"
(@_root_.List.cons
@_root_.String
"avx512vpopcntdq"
(@_root_.List.cons
@_root_.String
"bmi"
(@_root_.List.cons
@_root_.String
"bmi2"
(@_root_.List.cons
@_root_.String
"branchfusion"
(@_root_.List.cons
@_root_.String
"clflushopt"
(@_root_.List.cons
@_root_.String
"clwb"
(@_root_.List.cons
@_root_.String
"clzero"
(@_root_.List.cons
@_root_.String
"cmov"
(@_root_.List.cons
@_root_.String
"crc32"
(@_root_.List.cons
@_root_.String
"cx16"
(@_root_.List.cons
@_root_.String
"cx8"
(@_root_.List.cons
@_root_.String
"f16c"
(@_root_.List.cons
@_root_.String
"fast_15bytenop"
(@_root_.List.cons
@_root_.String
"fast_bextr"
(@_root_.List.cons
@_root_.String
"fast_dpwssd"
(@_root_.List.cons
@_root_.String
"fast_imm16"
(@_root_.List.cons
@_root_.String
"fast_lzcnt"
(@_root_.List.cons
@_root_.String
"fast_movbe"
(@_root_.List.cons
@_root_.String
"fast_scalar_fsqrt"
(@_root_.List.cons
@_root_.String
"fast_scalar_shift_masks"
(@_root_.List.cons
@_root_.String
"fast_variable_perlane_shuffle"
(@_root_.List.cons
@_root_.String
"fast_vector_fsqrt"
(@_root_.List.cons
@_root_.String
"fma"
(@_root_.List.cons
@_root_.String
"fsgsbase"
(@_root_.List.cons
@_root_.String
"fsrm"
(@_root_.List.cons
@_root_.String
"fxsr"
(@_root_.List.cons
@_root_.String
"gfni"
(@_root_.List.cons
@_root_.String
"idivq_to_divl"
(@_root_.List.cons
@_root_.String
"invpcid"
(@_root_.List.cons
@_root_.String
"lzcnt"
(@_root_.List.cons
@_root_.String
"macrofusion"
(@_root_.List.cons
@_root_.String
"mmx"
(@_root_.List.cons
@_root_.String
"movbe"
(@_root_.List.cons
@_root_.String
"mwaitx"
(@_root_.List.cons
@_root_.String
"nopl"
(@_root_.List.cons
@_root_.String
"pclmul"
(@_root_.List.cons
@_root_.String
"pku"
(@_root_.List.cons
@_root_.String
"popcnt"
(@_root_.List.cons
@_root_.String
"prfchw"
(@_root_.List.cons
@_root_.String
"rdpid"
(@_root_.List.cons
@_root_.String
"rdpru"
(@_root_.List.cons
@_root_.String
"rdrnd"
(@_root_.List.cons
@_root_.String
"rdseed"
(@_root_.List.cons
@_root_.String
"sahf"
(@_root_.List.cons
@_root_.String
"sbb_dep_breaking"
(@_root_.List.cons
@_root_.String
"sha"
(@_root_.List.cons
@_root_.String
"shstk"
(@_root_.List.cons
@_root_.String
"smap"
(@_root_.List.cons
@_root_.String
"smep"
(@_root_.List.cons
@_root_.String
"sse"
(@_root_.List.cons
@_root_.String
"sse2"
(@_root_.List.cons
@_root_.String
"sse3"
(@_root_.List.cons
@_root_.String
"sse4_1"
(@_root_.List.cons
@_root_.String
"sse4_2"
(@_root_.List.cons
@_root_.String
"sse4a"
(@_root_.List.cons
@_root_.String
"ssse3"
(@_root_.List.cons
@_root_.String
"vaes"
(@_root_.List.cons
@_root_.String
"vpclmulqdq"
(@_root_.List.cons
@_root_.String
"vzeroupper"
(@_root_.List.cons
@_root_.String
"wbnoinvd"
(@_root_.List.cons
@_root_.String
"x87"
(@_root_.List.cons
@_root_.String
"xsave"
(@_root_.List.cons
@_root_.String
"xsavec"
(@_root_.List.cons
@_root_.String
"xsaveopt"
(@_root_.List.cons
@_root_.String
"xsaves"
(@_root_.List.nil
@_root_.String))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
(@_root_.Option.some
@_root_.Bool
@_root_.Bool.false)
@_root_.Air2Lean.FloatSemantics.ieee)
"slices.bumpAt"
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.List.nil
@_root_.Nat))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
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
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.Air2Lean.Op.cmp
@_root_.Air2Lean.CmpOp.lt
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.condBr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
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
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.Air2Lean.Op.elemPtr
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
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.arith
@_root_.Air2Lean.ArithOp.add
@_root_.Air2Lean.Mode.wrap
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9))))
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10))))))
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.ptrElemVal
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Ty
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10))))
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
(@_root_.Air2Lean.Ty.int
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
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.bool
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.noreturn
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn (usize, usize) noreturn")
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
(@_root_.Air2Lean.Ty.array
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
@_root_.Bool.false)
(@_root_.List.nil
@_root_.Air2Lean.Ty)))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Layout
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.nil
@_root_.Air2Lean.Layout)))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Global
(@_root_.List.nil
@_root_.Air2Lean.Global))
(@_root_.List.toArray
@_root_.Air2Lean.Identity.Record
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"slices.bumpAt"
(@_root_.Option.some
@_root_.String
"root")
"slices.bumpAt"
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
"linux"
(@_root_.Option.some
@_root_.String
"[\"0.17.1\",\"x86_64-linux.5.10...7.2-gnu.2.31\",\"gnu\",\"znver4\",[\"64bit\",\"adx\",\"aes\",\"allow_light_256_bit\",\"avx\",\"avx2\",\"avx512bf16\",\"avx512bitalg\",\"avx512bw\",\"avx512cd\",\"avx512dq\",\"avx512f\",\"avx512ifma\",\"avx512vbmi\",\"avx512vbmi2\",\"avx512vl\",\"avx512vnni\",\"avx512vpopcntdq\",\"bmi\",\"bmi2\",\"branchfusion\",\"clflushopt\",\"clwb\",\"clzero\",\"cmov\",\"crc32\",\"cx16\",\"cx8\",\"f16c\",\"fast_15bytenop\",\"fast_bextr\",\"fast_dpwssd\",\"fast_imm16\",\"fast_lzcnt\",\"fast_movbe\",\"fast_scalar_fsqrt\",\"fast_scalar_shift_masks\",\"fast_variable_perlane_shuffle\",\"fast_vector_fsqrt\",\"fma\",\"fsgsbase\",\"fsrm\",\"fxsr\",\"gfni\",\"idivq_to_divl\",\"invpcid\",\"lzcnt\",\"macrofusion\",\"mmx\",\"movbe\",\"mwaitx\",\"nopl\",\"pclmul\",\"pku\",\"popcnt\",\"prfchw\",\"rdpid\",\"rdpru\",\"rdrnd\",\"rdseed\",\"sahf\",\"sbb_dep_breaking\",\"sha\",\"shstk\",\"smap\",\"smep\",\"sse\",\"sse2\",\"sse3\",\"sse4_1\",\"sse4_2\",\"sse4a\",\"ssse3\",\"vaes\",\"vpclmulqdq\",\"vzeroupper\",\"wbnoinvd\",\"x87\",\"xsave\",\"xsavec\",\"xsaveopt\",\"xsaves\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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
(@_root_.Air2Lean.NameBlocks.mk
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
"slices.Color"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat))))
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
"Empty"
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
"TooLong"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))))))

noncomputable def source_3 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_17_1
"x86_64"
"linux"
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
"64bit"
(@_root_.List.cons
@_root_.String
"adx"
(@_root_.List.cons
@_root_.String
"aes"
(@_root_.List.cons
@_root_.String
"allow_light_256_bit"
(@_root_.List.cons
@_root_.String
"avx"
(@_root_.List.cons
@_root_.String
"avx2"
(@_root_.List.cons
@_root_.String
"avx512bf16"
(@_root_.List.cons
@_root_.String
"avx512bitalg"
(@_root_.List.cons
@_root_.String
"avx512bw"
(@_root_.List.cons
@_root_.String
"avx512cd"
(@_root_.List.cons
@_root_.String
"avx512dq"
(@_root_.List.cons
@_root_.String
"avx512f"
(@_root_.List.cons
@_root_.String
"avx512ifma"
(@_root_.List.cons
@_root_.String
"avx512vbmi"
(@_root_.List.cons
@_root_.String
"avx512vbmi2"
(@_root_.List.cons
@_root_.String
"avx512vl"
(@_root_.List.cons
@_root_.String
"avx512vnni"
(@_root_.List.cons
@_root_.String
"avx512vpopcntdq"
(@_root_.List.cons
@_root_.String
"bmi"
(@_root_.List.cons
@_root_.String
"bmi2"
(@_root_.List.cons
@_root_.String
"branchfusion"
(@_root_.List.cons
@_root_.String
"clflushopt"
(@_root_.List.cons
@_root_.String
"clwb"
(@_root_.List.cons
@_root_.String
"clzero"
(@_root_.List.cons
@_root_.String
"cmov"
(@_root_.List.cons
@_root_.String
"crc32"
(@_root_.List.cons
@_root_.String
"cx16"
(@_root_.List.cons
@_root_.String
"cx8"
(@_root_.List.cons
@_root_.String
"f16c"
(@_root_.List.cons
@_root_.String
"fast_15bytenop"
(@_root_.List.cons
@_root_.String
"fast_bextr"
(@_root_.List.cons
@_root_.String
"fast_dpwssd"
(@_root_.List.cons
@_root_.String
"fast_imm16"
(@_root_.List.cons
@_root_.String
"fast_lzcnt"
(@_root_.List.cons
@_root_.String
"fast_movbe"
(@_root_.List.cons
@_root_.String
"fast_scalar_fsqrt"
(@_root_.List.cons
@_root_.String
"fast_scalar_shift_masks"
(@_root_.List.cons
@_root_.String
"fast_variable_perlane_shuffle"
(@_root_.List.cons
@_root_.String
"fast_vector_fsqrt"
(@_root_.List.cons
@_root_.String
"fma"
(@_root_.List.cons
@_root_.String
"fsgsbase"
(@_root_.List.cons
@_root_.String
"fsrm"
(@_root_.List.cons
@_root_.String
"fxsr"
(@_root_.List.cons
@_root_.String
"gfni"
(@_root_.List.cons
@_root_.String
"idivq_to_divl"
(@_root_.List.cons
@_root_.String
"invpcid"
(@_root_.List.cons
@_root_.String
"lzcnt"
(@_root_.List.cons
@_root_.String
"macrofusion"
(@_root_.List.cons
@_root_.String
"mmx"
(@_root_.List.cons
@_root_.String
"movbe"
(@_root_.List.cons
@_root_.String
"mwaitx"
(@_root_.List.cons
@_root_.String
"nopl"
(@_root_.List.cons
@_root_.String
"pclmul"
(@_root_.List.cons
@_root_.String
"pku"
(@_root_.List.cons
@_root_.String
"popcnt"
(@_root_.List.cons
@_root_.String
"prfchw"
(@_root_.List.cons
@_root_.String
"rdpid"
(@_root_.List.cons
@_root_.String
"rdpru"
(@_root_.List.cons
@_root_.String
"rdrnd"
(@_root_.List.cons
@_root_.String
"rdseed"
(@_root_.List.cons
@_root_.String
"sahf"
(@_root_.List.cons
@_root_.String
"sbb_dep_breaking"
(@_root_.List.cons
@_root_.String
"sha"
(@_root_.List.cons
@_root_.String
"shstk"
(@_root_.List.cons
@_root_.String
"smap"
(@_root_.List.cons
@_root_.String
"smep"
(@_root_.List.cons
@_root_.String
"sse"
(@_root_.List.cons
@_root_.String
"sse2"
(@_root_.List.cons
@_root_.String
"sse3"
(@_root_.List.cons
@_root_.String
"sse4_1"
(@_root_.List.cons
@_root_.String
"sse4_2"
(@_root_.List.cons
@_root_.String
"sse4a"
(@_root_.List.cons
@_root_.String
"ssse3"
(@_root_.List.cons
@_root_.String
"vaes"
(@_root_.List.cons
@_root_.String
"vpclmulqdq"
(@_root_.List.cons
@_root_.String
"vzeroupper"
(@_root_.List.cons
@_root_.String
"wbnoinvd"
(@_root_.List.cons
@_root_.String
"x87"
(@_root_.List.cons
@_root_.String
"xsave"
(@_root_.List.cons
@_root_.String
"xsavec"
(@_root_.List.cons
@_root_.String
"xsaveopt"
(@_root_.List.cons
@_root_.String
"xsaves"
(@_root_.List.nil
@_root_.String))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
(@_root_.Option.some
@_root_.Bool
@_root_.Bool.false)
@_root_.Air2Lean.FloatSemantics.ieee)
"slices.clear"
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.sliceLen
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.memset
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.Air2Lean.Val.undef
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.Air2Lean.Op.ret
@_root_.Air2Lean.Val.void))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))
(@_root_.List.toArray
@_root_.Air2Lean.Ty
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"slice"
@_root_.Bool.false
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
(@_root_.Air2Lean.Ty.int
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 64)
(@_root_.instOfNatNat
(nat_lit 64))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.int
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.noreturn
(@_root_.List.nil
@_root_.Air2Lean.Ty)))))))
(@_root_.List.toArray
@_root_.Air2Lean.Layout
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.nil
@_root_.Air2Lean.Layout)))))))
(@_root_.List.toArray
@_root_.Air2Lean.Global
(@_root_.List.nil
@_root_.Air2Lean.Global))
(@_root_.List.toArray
@_root_.Air2Lean.Identity.Record
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"slices.clear"
(@_root_.Option.some
@_root_.String
"root")
"slices.clear"
(@_root_.Option.none
@_root_.String))
(@_root_.List.nil
@_root_.Air2Lean.Identity.Record)))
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
"linux"
(@_root_.Option.some
@_root_.String
"[\"0.17.1\",\"x86_64-linux.5.10...7.2-gnu.2.31\",\"gnu\",\"znver4\",[\"64bit\",\"adx\",\"aes\",\"allow_light_256_bit\",\"avx\",\"avx2\",\"avx512bf16\",\"avx512bitalg\",\"avx512bw\",\"avx512cd\",\"avx512dq\",\"avx512f\",\"avx512ifma\",\"avx512vbmi\",\"avx512vbmi2\",\"avx512vl\",\"avx512vnni\",\"avx512vpopcntdq\",\"bmi\",\"bmi2\",\"branchfusion\",\"clflushopt\",\"clwb\",\"clzero\",\"cmov\",\"crc32\",\"cx16\",\"cx8\",\"f16c\",\"fast_15bytenop\",\"fast_bextr\",\"fast_dpwssd\",\"fast_imm16\",\"fast_lzcnt\",\"fast_movbe\",\"fast_scalar_fsqrt\",\"fast_scalar_shift_masks\",\"fast_variable_perlane_shuffle\",\"fast_vector_fsqrt\",\"fma\",\"fsgsbase\",\"fsrm\",\"fxsr\",\"gfni\",\"idivq_to_divl\",\"invpcid\",\"lzcnt\",\"macrofusion\",\"mmx\",\"movbe\",\"mwaitx\",\"nopl\",\"pclmul\",\"pku\",\"popcnt\",\"prfchw\",\"rdpid\",\"rdpru\",\"rdrnd\",\"rdseed\",\"sahf\",\"sbb_dep_breaking\",\"sha\",\"shstk\",\"smap\",\"smep\",\"sse\",\"sse2\",\"sse3\",\"sse4_1\",\"sse4_2\",\"sse4a\",\"ssse3\",\"vaes\",\"vpclmulqdq\",\"vzeroupper\",\"wbnoinvd\",\"x87\",\"xsave\",\"xsavec\",\"xsaveopt\",\"xsaves\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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
(@_root_.Air2Lean.NameBlocks.mk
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
"slices.Color"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat))))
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
"Empty"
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
"TooLong"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))))))

noncomputable def source_4 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_17_1
"x86_64"
"linux"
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
"64bit"
(@_root_.List.cons
@_root_.String
"adx"
(@_root_.List.cons
@_root_.String
"aes"
(@_root_.List.cons
@_root_.String
"allow_light_256_bit"
(@_root_.List.cons
@_root_.String
"avx"
(@_root_.List.cons
@_root_.String
"avx2"
(@_root_.List.cons
@_root_.String
"avx512bf16"
(@_root_.List.cons
@_root_.String
"avx512bitalg"
(@_root_.List.cons
@_root_.String
"avx512bw"
(@_root_.List.cons
@_root_.String
"avx512cd"
(@_root_.List.cons
@_root_.String
"avx512dq"
(@_root_.List.cons
@_root_.String
"avx512f"
(@_root_.List.cons
@_root_.String
"avx512ifma"
(@_root_.List.cons
@_root_.String
"avx512vbmi"
(@_root_.List.cons
@_root_.String
"avx512vbmi2"
(@_root_.List.cons
@_root_.String
"avx512vl"
(@_root_.List.cons
@_root_.String
"avx512vnni"
(@_root_.List.cons
@_root_.String
"avx512vpopcntdq"
(@_root_.List.cons
@_root_.String
"bmi"
(@_root_.List.cons
@_root_.String
"bmi2"
(@_root_.List.cons
@_root_.String
"branchfusion"
(@_root_.List.cons
@_root_.String
"clflushopt"
(@_root_.List.cons
@_root_.String
"clwb"
(@_root_.List.cons
@_root_.String
"clzero"
(@_root_.List.cons
@_root_.String
"cmov"
(@_root_.List.cons
@_root_.String
"crc32"
(@_root_.List.cons
@_root_.String
"cx16"
(@_root_.List.cons
@_root_.String
"cx8"
(@_root_.List.cons
@_root_.String
"f16c"
(@_root_.List.cons
@_root_.String
"fast_15bytenop"
(@_root_.List.cons
@_root_.String
"fast_bextr"
(@_root_.List.cons
@_root_.String
"fast_dpwssd"
(@_root_.List.cons
@_root_.String
"fast_imm16"
(@_root_.List.cons
@_root_.String
"fast_lzcnt"
(@_root_.List.cons
@_root_.String
"fast_movbe"
(@_root_.List.cons
@_root_.String
"fast_scalar_fsqrt"
(@_root_.List.cons
@_root_.String
"fast_scalar_shift_masks"
(@_root_.List.cons
@_root_.String
"fast_variable_perlane_shuffle"
(@_root_.List.cons
@_root_.String
"fast_vector_fsqrt"
(@_root_.List.cons
@_root_.String
"fma"
(@_root_.List.cons
@_root_.String
"fsgsbase"
(@_root_.List.cons
@_root_.String
"fsrm"
(@_root_.List.cons
@_root_.String
"fxsr"
(@_root_.List.cons
@_root_.String
"gfni"
(@_root_.List.cons
@_root_.String
"idivq_to_divl"
(@_root_.List.cons
@_root_.String
"invpcid"
(@_root_.List.cons
@_root_.String
"lzcnt"
(@_root_.List.cons
@_root_.String
"macrofusion"
(@_root_.List.cons
@_root_.String
"mmx"
(@_root_.List.cons
@_root_.String
"movbe"
(@_root_.List.cons
@_root_.String
"mwaitx"
(@_root_.List.cons
@_root_.String
"nopl"
(@_root_.List.cons
@_root_.String
"pclmul"
(@_root_.List.cons
@_root_.String
"pku"
(@_root_.List.cons
@_root_.String
"popcnt"
(@_root_.List.cons
@_root_.String
"prfchw"
(@_root_.List.cons
@_root_.String
"rdpid"
(@_root_.List.cons
@_root_.String
"rdpru"
(@_root_.List.cons
@_root_.String
"rdrnd"
(@_root_.List.cons
@_root_.String
"rdseed"
(@_root_.List.cons
@_root_.String
"sahf"
(@_root_.List.cons
@_root_.String
"sbb_dep_breaking"
(@_root_.List.cons
@_root_.String
"sha"
(@_root_.List.cons
@_root_.String
"shstk"
(@_root_.List.cons
@_root_.String
"smap"
(@_root_.List.cons
@_root_.String
"smep"
(@_root_.List.cons
@_root_.String
"sse"
(@_root_.List.cons
@_root_.String
"sse2"
(@_root_.List.cons
@_root_.String
"sse3"
(@_root_.List.cons
@_root_.String
"sse4_1"
(@_root_.List.cons
@_root_.String
"sse4_2"
(@_root_.List.cons
@_root_.String
"sse4a"
(@_root_.List.cons
@_root_.String
"ssse3"
(@_root_.List.cons
@_root_.String
"vaes"
(@_root_.List.cons
@_root_.String
"vpclmulqdq"
(@_root_.List.cons
@_root_.String
"vzeroupper"
(@_root_.List.cons
@_root_.String
"wbnoinvd"
(@_root_.List.cons
@_root_.String
"x87"
(@_root_.List.cons
@_root_.String
"xsave"
(@_root_.List.cons
@_root_.String
"xsavec"
(@_root_.List.cons
@_root_.String
"xsaveopt"
(@_root_.List.cons
@_root_.String
"xsaves"
(@_root_.List.nil
@_root_.String))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
(@_root_.Option.some
@_root_.Bool
@_root_.Bool.false)
@_root_.Air2Lean.FloatSemantics.ieee)
"slices.colorName"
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
(@_root_.Air2Lean.Op.isNamedEnum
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.Air2Lean.Op.condBr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"debug.FullPanic((function 'defaultPanic')).invalidEnumValue"
@_root_.Bool.true
(@_root_.Option.none
@_root_.String))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.nil
@_root_.Air2Lean.Val))))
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.Air2Lean.Op.tagName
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
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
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
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.bitcast
@_root_.Bool.false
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Ty
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.enum
"slices.Color"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
@_root_.Bool.true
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
"red"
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
"green"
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
"blue"
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 2)
(@_root_.instOfNat
(nat_lit 2))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Int)))))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"slice"
@_root_.Bool.true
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
@_root_.Air2Lean.Ty.bool
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.noreturn
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn () noreturn")
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"slice"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.int
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.int
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8))))
(@_root_.List.nil
@_root_.Air2Lean.Ty)))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Layout
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
@_root_.Bool.true
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
"slices.colorName"
(@_root_.Option.some
@_root_.String
"root")
"slices.colorName"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"slices.Color"
(@_root_.Option.some
@_root_.String
"root")
"slices.Color"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"debug.FullPanic((function 'defaultPanic')).invalidEnumValue"
(@_root_.Option.some
@_root_.String
"std")
"debug.FullPanic((function 'defaultPanic')).invalidEnumValue"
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
"linux"
(@_root_.Option.some
@_root_.String
"[\"0.17.1\",\"x86_64-linux.5.10...7.2-gnu.2.31\",\"gnu\",\"znver4\",[\"64bit\",\"adx\",\"aes\",\"allow_light_256_bit\",\"avx\",\"avx2\",\"avx512bf16\",\"avx512bitalg\",\"avx512bw\",\"avx512cd\",\"avx512dq\",\"avx512f\",\"avx512ifma\",\"avx512vbmi\",\"avx512vbmi2\",\"avx512vl\",\"avx512vnni\",\"avx512vpopcntdq\",\"bmi\",\"bmi2\",\"branchfusion\",\"clflushopt\",\"clwb\",\"clzero\",\"cmov\",\"crc32\",\"cx16\",\"cx8\",\"f16c\",\"fast_15bytenop\",\"fast_bextr\",\"fast_dpwssd\",\"fast_imm16\",\"fast_lzcnt\",\"fast_movbe\",\"fast_scalar_fsqrt\",\"fast_scalar_shift_masks\",\"fast_variable_perlane_shuffle\",\"fast_vector_fsqrt\",\"fma\",\"fsgsbase\",\"fsrm\",\"fxsr\",\"gfni\",\"idivq_to_divl\",\"invpcid\",\"lzcnt\",\"macrofusion\",\"mmx\",\"movbe\",\"mwaitx\",\"nopl\",\"pclmul\",\"pku\",\"popcnt\",\"prfchw\",\"rdpid\",\"rdpru\",\"rdrnd\",\"rdseed\",\"sahf\",\"sbb_dep_breaking\",\"sha\",\"shstk\",\"smap\",\"smep\",\"sse\",\"sse2\",\"sse3\",\"sse4_1\",\"sse4_2\",\"sse4a\",\"ssse3\",\"vaes\",\"vpclmulqdq\",\"vzeroupper\",\"wbnoinvd\",\"x87\",\"xsave\",\"xsavec\",\"xsaveopt\",\"xsaves\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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
(@_root_.Air2Lean.NameBlocks.mk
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
"slices.Color"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat))))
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
"Empty"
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
"TooLong"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))))))

noncomputable def source_5 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_17_1
"x86_64"
"linux"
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
"64bit"
(@_root_.List.cons
@_root_.String
"adx"
(@_root_.List.cons
@_root_.String
"aes"
(@_root_.List.cons
@_root_.String
"allow_light_256_bit"
(@_root_.List.cons
@_root_.String
"avx"
(@_root_.List.cons
@_root_.String
"avx2"
(@_root_.List.cons
@_root_.String
"avx512bf16"
(@_root_.List.cons
@_root_.String
"avx512bitalg"
(@_root_.List.cons
@_root_.String
"avx512bw"
(@_root_.List.cons
@_root_.String
"avx512cd"
(@_root_.List.cons
@_root_.String
"avx512dq"
(@_root_.List.cons
@_root_.String
"avx512f"
(@_root_.List.cons
@_root_.String
"avx512ifma"
(@_root_.List.cons
@_root_.String
"avx512vbmi"
(@_root_.List.cons
@_root_.String
"avx512vbmi2"
(@_root_.List.cons
@_root_.String
"avx512vl"
(@_root_.List.cons
@_root_.String
"avx512vnni"
(@_root_.List.cons
@_root_.String
"avx512vpopcntdq"
(@_root_.List.cons
@_root_.String
"bmi"
(@_root_.List.cons
@_root_.String
"bmi2"
(@_root_.List.cons
@_root_.String
"branchfusion"
(@_root_.List.cons
@_root_.String
"clflushopt"
(@_root_.List.cons
@_root_.String
"clwb"
(@_root_.List.cons
@_root_.String
"clzero"
(@_root_.List.cons
@_root_.String
"cmov"
(@_root_.List.cons
@_root_.String
"crc32"
(@_root_.List.cons
@_root_.String
"cx16"
(@_root_.List.cons
@_root_.String
"cx8"
(@_root_.List.cons
@_root_.String
"f16c"
(@_root_.List.cons
@_root_.String
"fast_15bytenop"
(@_root_.List.cons
@_root_.String
"fast_bextr"
(@_root_.List.cons
@_root_.String
"fast_dpwssd"
(@_root_.List.cons
@_root_.String
"fast_imm16"
(@_root_.List.cons
@_root_.String
"fast_lzcnt"
(@_root_.List.cons
@_root_.String
"fast_movbe"
(@_root_.List.cons
@_root_.String
"fast_scalar_fsqrt"
(@_root_.List.cons
@_root_.String
"fast_scalar_shift_masks"
(@_root_.List.cons
@_root_.String
"fast_variable_perlane_shuffle"
(@_root_.List.cons
@_root_.String
"fast_vector_fsqrt"
(@_root_.List.cons
@_root_.String
"fma"
(@_root_.List.cons
@_root_.String
"fsgsbase"
(@_root_.List.cons
@_root_.String
"fsrm"
(@_root_.List.cons
@_root_.String
"fxsr"
(@_root_.List.cons
@_root_.String
"gfni"
(@_root_.List.cons
@_root_.String
"idivq_to_divl"
(@_root_.List.cons
@_root_.String
"invpcid"
(@_root_.List.cons
@_root_.String
"lzcnt"
(@_root_.List.cons
@_root_.String
"macrofusion"
(@_root_.List.cons
@_root_.String
"mmx"
(@_root_.List.cons
@_root_.String
"movbe"
(@_root_.List.cons
@_root_.String
"mwaitx"
(@_root_.List.cons
@_root_.String
"nopl"
(@_root_.List.cons
@_root_.String
"pclmul"
(@_root_.List.cons
@_root_.String
"pku"
(@_root_.List.cons
@_root_.String
"popcnt"
(@_root_.List.cons
@_root_.String
"prfchw"
(@_root_.List.cons
@_root_.String
"rdpid"
(@_root_.List.cons
@_root_.String
"rdpru"
(@_root_.List.cons
@_root_.String
"rdrnd"
(@_root_.List.cons
@_root_.String
"rdseed"
(@_root_.List.cons
@_root_.String
"sahf"
(@_root_.List.cons
@_root_.String
"sbb_dep_breaking"
(@_root_.List.cons
@_root_.String
"sha"
(@_root_.List.cons
@_root_.String
"shstk"
(@_root_.List.cons
@_root_.String
"smap"
(@_root_.List.cons
@_root_.String
"smep"
(@_root_.List.cons
@_root_.String
"sse"
(@_root_.List.cons
@_root_.String
"sse2"
(@_root_.List.cons
@_root_.String
"sse3"
(@_root_.List.cons
@_root_.String
"sse4_1"
(@_root_.List.cons
@_root_.String
"sse4_2"
(@_root_.List.cons
@_root_.String
"sse4a"
(@_root_.List.cons
@_root_.String
"ssse3"
(@_root_.List.cons
@_root_.String
"vaes"
(@_root_.List.cons
@_root_.String
"vpclmulqdq"
(@_root_.List.cons
@_root_.String
"vzeroupper"
(@_root_.List.cons
@_root_.String
"wbnoinvd"
(@_root_.List.cons
@_root_.String
"x87"
(@_root_.List.cons
@_root_.String
"xsave"
(@_root_.List.cons
@_root_.String
"xsavec"
(@_root_.List.cons
@_root_.String
"xsaveopt"
(@_root_.List.cons
@_root_.String
"xsaves"
(@_root_.List.nil
@_root_.String))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
(@_root_.Option.some
@_root_.Bool
@_root_.Bool.false)
@_root_.Air2Lean.FloatSemantics.ieee)
"slices.copy"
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.List.nil
@_root_.Nat))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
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
(nat_lit 24)
(@_root_.instOfNatNat
(nat_lit 24)))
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
(@_root_.Air2Lean.Op.sliceLen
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.Air2Lean.Op.sliceLen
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.Air2Lean.Op.cmp
@_root_.Air2Lean.CmpOp.eq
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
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
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.condBr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))
(@_root_.List.toArray
@_root_.Air2Lean.Inst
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
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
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
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"debug.FullPanic((function 'defaultPanic')).copyLenMismatch"
@_root_.Bool.true
(@_root_.Option.none
@_root_.String))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.nil
@_root_.Air2Lean.Val))))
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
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
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.slicePtr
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
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.slicePtr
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
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.ptrAdd
@_root_.Bool.false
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
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.ptrAdd
@_root_.Bool.false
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
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.Air2Lean.Op.cmp
@_root_.Air2Lean.CmpOp.ge
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11))))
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
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.Air2Lean.Op.cmp
@_root_.Air2Lean.CmpOp.ge
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10))))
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.Air2Lean.Op.boolOr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14))))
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
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.condBr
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
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17)))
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
(nat_lit 20)
(@_root_.instOfNatNat
(nat_lit 20)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"debug.FullPanic((function 'defaultPanic')).memcpyAlias"
@_root_.Bool.true
(@_root_.Option.none
@_root_.String))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.nil
@_root_.Air2Lean.Val))))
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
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
(nat_lit 22)
(@_root_.instOfNatNat
(nat_lit 22)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.memcpy
@_root_.Bool.false
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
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
(nat_lit 23)
(@_root_.instOfNatNat
(nat_lit 23)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.ret
@_root_.Air2Lean.Val.void))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Ty
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"slice"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"slice"
@_root_.Bool.true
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
@_root_.Air2Lean.Ty.noreturn
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn () noreturn")
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"many"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"many"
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
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8))))
(@_root_.List.nil
@_root_.Air2Lean.Ty))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.nil
@_root_.Air2Lean.Layout))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Global
(@_root_.List.nil
@_root_.Air2Lean.Global))
(@_root_.List.toArray
@_root_.Air2Lean.Identity.Record
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"slices.copy"
(@_root_.Option.some
@_root_.String
"root")
"slices.copy"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"debug.FullPanic((function 'defaultPanic')).copyLenMismatch"
(@_root_.Option.some
@_root_.String
"std")
"debug.FullPanic((function 'defaultPanic')).copyLenMismatch"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"debug.FullPanic((function 'defaultPanic')).memcpyAlias"
(@_root_.Option.some
@_root_.String
"std")
"debug.FullPanic((function 'defaultPanic')).memcpyAlias"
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
"linux"
(@_root_.Option.some
@_root_.String
"[\"0.17.1\",\"x86_64-linux.5.10...7.2-gnu.2.31\",\"gnu\",\"znver4\",[\"64bit\",\"adx\",\"aes\",\"allow_light_256_bit\",\"avx\",\"avx2\",\"avx512bf16\",\"avx512bitalg\",\"avx512bw\",\"avx512cd\",\"avx512dq\",\"avx512f\",\"avx512ifma\",\"avx512vbmi\",\"avx512vbmi2\",\"avx512vl\",\"avx512vnni\",\"avx512vpopcntdq\",\"bmi\",\"bmi2\",\"branchfusion\",\"clflushopt\",\"clwb\",\"clzero\",\"cmov\",\"crc32\",\"cx16\",\"cx8\",\"f16c\",\"fast_15bytenop\",\"fast_bextr\",\"fast_dpwssd\",\"fast_imm16\",\"fast_lzcnt\",\"fast_movbe\",\"fast_scalar_fsqrt\",\"fast_scalar_shift_masks\",\"fast_variable_perlane_shuffle\",\"fast_vector_fsqrt\",\"fma\",\"fsgsbase\",\"fsrm\",\"fxsr\",\"gfni\",\"idivq_to_divl\",\"invpcid\",\"lzcnt\",\"macrofusion\",\"mmx\",\"movbe\",\"mwaitx\",\"nopl\",\"pclmul\",\"pku\",\"popcnt\",\"prfchw\",\"rdpid\",\"rdpru\",\"rdrnd\",\"rdseed\",\"sahf\",\"sbb_dep_breaking\",\"sha\",\"shstk\",\"smap\",\"smep\",\"sse\",\"sse2\",\"sse3\",\"sse4_1\",\"sse4_2\",\"sse4a\",\"ssse3\",\"vaes\",\"vpclmulqdq\",\"vzeroupper\",\"wbnoinvd\",\"x87\",\"xsave\",\"xsavec\",\"xsaveopt\",\"xsaves\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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
(@_root_.Air2Lean.NameBlocks.mk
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
"slices.Color"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat))))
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
"Empty"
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
"TooLong"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))))))

noncomputable def source_6 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_17_1
"x86_64"
"linux"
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
"64bit"
(@_root_.List.cons
@_root_.String
"adx"
(@_root_.List.cons
@_root_.String
"aes"
(@_root_.List.cons
@_root_.String
"allow_light_256_bit"
(@_root_.List.cons
@_root_.String
"avx"
(@_root_.List.cons
@_root_.String
"avx2"
(@_root_.List.cons
@_root_.String
"avx512bf16"
(@_root_.List.cons
@_root_.String
"avx512bitalg"
(@_root_.List.cons
@_root_.String
"avx512bw"
(@_root_.List.cons
@_root_.String
"avx512cd"
(@_root_.List.cons
@_root_.String
"avx512dq"
(@_root_.List.cons
@_root_.String
"avx512f"
(@_root_.List.cons
@_root_.String
"avx512ifma"
(@_root_.List.cons
@_root_.String
"avx512vbmi"
(@_root_.List.cons
@_root_.String
"avx512vbmi2"
(@_root_.List.cons
@_root_.String
"avx512vl"
(@_root_.List.cons
@_root_.String
"avx512vnni"
(@_root_.List.cons
@_root_.String
"avx512vpopcntdq"
(@_root_.List.cons
@_root_.String
"bmi"
(@_root_.List.cons
@_root_.String
"bmi2"
(@_root_.List.cons
@_root_.String
"branchfusion"
(@_root_.List.cons
@_root_.String
"clflushopt"
(@_root_.List.cons
@_root_.String
"clwb"
(@_root_.List.cons
@_root_.String
"clzero"
(@_root_.List.cons
@_root_.String
"cmov"
(@_root_.List.cons
@_root_.String
"crc32"
(@_root_.List.cons
@_root_.String
"cx16"
(@_root_.List.cons
@_root_.String
"cx8"
(@_root_.List.cons
@_root_.String
"f16c"
(@_root_.List.cons
@_root_.String
"fast_15bytenop"
(@_root_.List.cons
@_root_.String
"fast_bextr"
(@_root_.List.cons
@_root_.String
"fast_dpwssd"
(@_root_.List.cons
@_root_.String
"fast_imm16"
(@_root_.List.cons
@_root_.String
"fast_lzcnt"
(@_root_.List.cons
@_root_.String
"fast_movbe"
(@_root_.List.cons
@_root_.String
"fast_scalar_fsqrt"
(@_root_.List.cons
@_root_.String
"fast_scalar_shift_masks"
(@_root_.List.cons
@_root_.String
"fast_variable_perlane_shuffle"
(@_root_.List.cons
@_root_.String
"fast_vector_fsqrt"
(@_root_.List.cons
@_root_.String
"fma"
(@_root_.List.cons
@_root_.String
"fsgsbase"
(@_root_.List.cons
@_root_.String
"fsrm"
(@_root_.List.cons
@_root_.String
"fxsr"
(@_root_.List.cons
@_root_.String
"gfni"
(@_root_.List.cons
@_root_.String
"idivq_to_divl"
(@_root_.List.cons
@_root_.String
"invpcid"
(@_root_.List.cons
@_root_.String
"lzcnt"
(@_root_.List.cons
@_root_.String
"macrofusion"
(@_root_.List.cons
@_root_.String
"mmx"
(@_root_.List.cons
@_root_.String
"movbe"
(@_root_.List.cons
@_root_.String
"mwaitx"
(@_root_.List.cons
@_root_.String
"nopl"
(@_root_.List.cons
@_root_.String
"pclmul"
(@_root_.List.cons
@_root_.String
"pku"
(@_root_.List.cons
@_root_.String
"popcnt"
(@_root_.List.cons
@_root_.String
"prfchw"
(@_root_.List.cons
@_root_.String
"rdpid"
(@_root_.List.cons
@_root_.String
"rdpru"
(@_root_.List.cons
@_root_.String
"rdrnd"
(@_root_.List.cons
@_root_.String
"rdseed"
(@_root_.List.cons
@_root_.String
"sahf"
(@_root_.List.cons
@_root_.String
"sbb_dep_breaking"
(@_root_.List.cons
@_root_.String
"sha"
(@_root_.List.cons
@_root_.String
"shstk"
(@_root_.List.cons
@_root_.String
"smap"
(@_root_.List.cons
@_root_.String
"smep"
(@_root_.List.cons
@_root_.String
"sse"
(@_root_.List.cons
@_root_.String
"sse2"
(@_root_.List.cons
@_root_.String
"sse3"
(@_root_.List.cons
@_root_.String
"sse4_1"
(@_root_.List.cons
@_root_.String
"sse4_2"
(@_root_.List.cons
@_root_.String
"sse4a"
(@_root_.List.cons
@_root_.String
"ssse3"
(@_root_.List.cons
@_root_.String
"vaes"
(@_root_.List.cons
@_root_.String
"vpclmulqdq"
(@_root_.List.cons
@_root_.String
"vzeroupper"
(@_root_.List.cons
@_root_.String
"wbnoinvd"
(@_root_.List.cons
@_root_.String
"x87"
(@_root_.List.cons
@_root_.String
"xsave"
(@_root_.List.cons
@_root_.String
"xsavec"
(@_root_.List.cons
@_root_.String
"xsaveopt"
(@_root_.List.cons
@_root_.String
"xsaves"
(@_root_.List.nil
@_root_.String))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
(@_root_.Option.some
@_root_.Bool
@_root_.Bool.false)
@_root_.Air2Lean.FloatSemantics.ieee)
"slices.copyWithin"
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.List.cons
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.List.cons
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.List.nil
@_root_.Nat))))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.arg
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
(@_root_.Air2Lean.Op.arg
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
(nat_lit 37)
(@_root_.instOfNatNat
(nat_lit 37)))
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
(@_root_.Air2Lean.Op.slicePtr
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.ptrAdd
@_root_.Bool.false
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))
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
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.arith
@_root_.Air2Lean.ArithOp.add
@_root_.Air2Lean.Mode.unchecked
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.sliceLen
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
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.Air2Lean.Op.cmp
@_root_.Air2Lean.CmpOp.le
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))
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
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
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
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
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
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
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
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7))))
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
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
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.slice
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5))))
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
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.slicePtr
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.ptrAdd
@_root_.Bool.false
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15))))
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
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.arith
@_root_.Air2Lean.ArithOp.add
@_root_.Air2Lean.Mode.unchecked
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
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.sliceLen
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
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.Air2Lean.Op.cmp
@_root_.Air2Lean.CmpOp.le
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17))))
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
(nat_lit 21)
(@_root_.instOfNatNat
(nat_lit 21)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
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
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17))))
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
(nat_lit 24)
(@_root_.instOfNatNat
(nat_lit 24)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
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
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.slice
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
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
(nat_lit 26)
(@_root_.instOfNatNat
(nat_lit 26)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.sliceLen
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
(nat_lit 27)
(@_root_.instOfNatNat
(nat_lit 27)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.sliceLen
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
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.Air2Lean.Op.cmp
@_root_.Air2Lean.CmpOp.eq
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 26)
(@_root_.instOfNatNat
(nat_lit 26))))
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
(nat_lit 30)
(@_root_.instOfNatNat
(nat_lit 30)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.condBr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 28)
(@_root_.instOfNatNat
(nat_lit 28))))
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 29)
(@_root_.instOfNatNat
(nat_lit 29)))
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
(nat_lit 32)
(@_root_.instOfNatNat
(nat_lit 32)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"debug.FullPanic((function 'defaultPanic')).copyLenMismatch"
@_root_.Bool.true
(@_root_.Option.none
@_root_.String))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.nil
@_root_.Air2Lean.Val))))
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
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
(nat_lit 34)
(@_root_.instOfNatNat
(nat_lit 34)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.slicePtr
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
(nat_lit 35)
(@_root_.instOfNatNat
(nat_lit 35)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.memcpy
@_root_.Bool.true
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14))))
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
(nat_lit 36)
(@_root_.instOfNatNat
(nat_lit 36)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.ret
@_root_.Air2Lean.Val.void))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))))))))))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Ty
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"slice"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10))))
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
"many"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.bool
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.noreturn
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn (usize, usize) noreturn")
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn () noreturn")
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
@_root_.Air2Lean.Ty)))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.nil
@_root_.Air2Lean.Layout)))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Global
(@_root_.List.nil
@_root_.Air2Lean.Global))
(@_root_.List.toArray
@_root_.Air2Lean.Identity.Record
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"slices.copyWithin"
(@_root_.Option.some
@_root_.String
"root")
"slices.copyWithin"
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
"debug.FullPanic((function 'defaultPanic')).copyLenMismatch"
(@_root_.Option.some
@_root_.String
"std")
"debug.FullPanic((function 'defaultPanic')).copyLenMismatch"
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
"linux"
(@_root_.Option.some
@_root_.String
"[\"0.17.1\",\"x86_64-linux.5.10...7.2-gnu.2.31\",\"gnu\",\"znver4\",[\"64bit\",\"adx\",\"aes\",\"allow_light_256_bit\",\"avx\",\"avx2\",\"avx512bf16\",\"avx512bitalg\",\"avx512bw\",\"avx512cd\",\"avx512dq\",\"avx512f\",\"avx512ifma\",\"avx512vbmi\",\"avx512vbmi2\",\"avx512vl\",\"avx512vnni\",\"avx512vpopcntdq\",\"bmi\",\"bmi2\",\"branchfusion\",\"clflushopt\",\"clwb\",\"clzero\",\"cmov\",\"crc32\",\"cx16\",\"cx8\",\"f16c\",\"fast_15bytenop\",\"fast_bextr\",\"fast_dpwssd\",\"fast_imm16\",\"fast_lzcnt\",\"fast_movbe\",\"fast_scalar_fsqrt\",\"fast_scalar_shift_masks\",\"fast_variable_perlane_shuffle\",\"fast_vector_fsqrt\",\"fma\",\"fsgsbase\",\"fsrm\",\"fxsr\",\"gfni\",\"idivq_to_divl\",\"invpcid\",\"lzcnt\",\"macrofusion\",\"mmx\",\"movbe\",\"mwaitx\",\"nopl\",\"pclmul\",\"pku\",\"popcnt\",\"prfchw\",\"rdpid\",\"rdpru\",\"rdrnd\",\"rdseed\",\"sahf\",\"sbb_dep_breaking\",\"sha\",\"shstk\",\"smap\",\"smep\",\"sse\",\"sse2\",\"sse3\",\"sse4_1\",\"sse4_2\",\"sse4a\",\"ssse3\",\"vaes\",\"vpclmulqdq\",\"vzeroupper\",\"wbnoinvd\",\"x87\",\"xsave\",\"xsavec\",\"xsaveopt\",\"xsaves\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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
(@_root_.Air2Lean.NameBlocks.mk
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
"slices.Color"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat))))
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
"Empty"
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
"TooLong"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))))))

noncomputable def source_7 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_17_1
"x86_64"
"linux"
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
"64bit"
(@_root_.List.cons
@_root_.String
"adx"
(@_root_.List.cons
@_root_.String
"aes"
(@_root_.List.cons
@_root_.String
"allow_light_256_bit"
(@_root_.List.cons
@_root_.String
"avx"
(@_root_.List.cons
@_root_.String
"avx2"
(@_root_.List.cons
@_root_.String
"avx512bf16"
(@_root_.List.cons
@_root_.String
"avx512bitalg"
(@_root_.List.cons
@_root_.String
"avx512bw"
(@_root_.List.cons
@_root_.String
"avx512cd"
(@_root_.List.cons
@_root_.String
"avx512dq"
(@_root_.List.cons
@_root_.String
"avx512f"
(@_root_.List.cons
@_root_.String
"avx512ifma"
(@_root_.List.cons
@_root_.String
"avx512vbmi"
(@_root_.List.cons
@_root_.String
"avx512vbmi2"
(@_root_.List.cons
@_root_.String
"avx512vl"
(@_root_.List.cons
@_root_.String
"avx512vnni"
(@_root_.List.cons
@_root_.String
"avx512vpopcntdq"
(@_root_.List.cons
@_root_.String
"bmi"
(@_root_.List.cons
@_root_.String
"bmi2"
(@_root_.List.cons
@_root_.String
"branchfusion"
(@_root_.List.cons
@_root_.String
"clflushopt"
(@_root_.List.cons
@_root_.String
"clwb"
(@_root_.List.cons
@_root_.String
"clzero"
(@_root_.List.cons
@_root_.String
"cmov"
(@_root_.List.cons
@_root_.String
"crc32"
(@_root_.List.cons
@_root_.String
"cx16"
(@_root_.List.cons
@_root_.String
"cx8"
(@_root_.List.cons
@_root_.String
"f16c"
(@_root_.List.cons
@_root_.String
"fast_15bytenop"
(@_root_.List.cons
@_root_.String
"fast_bextr"
(@_root_.List.cons
@_root_.String
"fast_dpwssd"
(@_root_.List.cons
@_root_.String
"fast_imm16"
(@_root_.List.cons
@_root_.String
"fast_lzcnt"
(@_root_.List.cons
@_root_.String
"fast_movbe"
(@_root_.List.cons
@_root_.String
"fast_scalar_fsqrt"
(@_root_.List.cons
@_root_.String
"fast_scalar_shift_masks"
(@_root_.List.cons
@_root_.String
"fast_variable_perlane_shuffle"
(@_root_.List.cons
@_root_.String
"fast_vector_fsqrt"
(@_root_.List.cons
@_root_.String
"fma"
(@_root_.List.cons
@_root_.String
"fsgsbase"
(@_root_.List.cons
@_root_.String
"fsrm"
(@_root_.List.cons
@_root_.String
"fxsr"
(@_root_.List.cons
@_root_.String
"gfni"
(@_root_.List.cons
@_root_.String
"idivq_to_divl"
(@_root_.List.cons
@_root_.String
"invpcid"
(@_root_.List.cons
@_root_.String
"lzcnt"
(@_root_.List.cons
@_root_.String
"macrofusion"
(@_root_.List.cons
@_root_.String
"mmx"
(@_root_.List.cons
@_root_.String
"movbe"
(@_root_.List.cons
@_root_.String
"mwaitx"
(@_root_.List.cons
@_root_.String
"nopl"
(@_root_.List.cons
@_root_.String
"pclmul"
(@_root_.List.cons
@_root_.String
"pku"
(@_root_.List.cons
@_root_.String
"popcnt"
(@_root_.List.cons
@_root_.String
"prfchw"
(@_root_.List.cons
@_root_.String
"rdpid"
(@_root_.List.cons
@_root_.String
"rdpru"
(@_root_.List.cons
@_root_.String
"rdrnd"
(@_root_.List.cons
@_root_.String
"rdseed"
(@_root_.List.cons
@_root_.String
"sahf"
(@_root_.List.cons
@_root_.String
"sbb_dep_breaking"
(@_root_.List.cons
@_root_.String
"sha"
(@_root_.List.cons
@_root_.String
"shstk"
(@_root_.List.cons
@_root_.String
"smap"
(@_root_.List.cons
@_root_.String
"smep"
(@_root_.List.cons
@_root_.String
"sse"
(@_root_.List.cons
@_root_.String
"sse2"
(@_root_.List.cons
@_root_.String
"sse3"
(@_root_.List.cons
@_root_.String
"sse4_1"
(@_root_.List.cons
@_root_.String
"sse4_2"
(@_root_.List.cons
@_root_.String
"sse4a"
(@_root_.List.cons
@_root_.String
"ssse3"
(@_root_.List.cons
@_root_.String
"vaes"
(@_root_.List.cons
@_root_.String
"vpclmulqdq"
(@_root_.List.cons
@_root_.String
"vzeroupper"
(@_root_.List.cons
@_root_.String
"wbnoinvd"
(@_root_.List.cons
@_root_.String
"x87"
(@_root_.List.cons
@_root_.String
"xsave"
(@_root_.List.cons
@_root_.String
"xsavec"
(@_root_.List.cons
@_root_.String
"xsaveopt"
(@_root_.List.cons
@_root_.String
"xsaves"
(@_root_.List.nil
@_root_.String))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
(@_root_.Option.some
@_root_.Bool
@_root_.Bool.false)
@_root_.Air2Lean.FloatSemantics.ieee)
"slices.factorial"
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
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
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
(@_root_.Air2Lean.Op.cmp
@_root_.Air2Lean.CmpOp.lt
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 8)
(@_root_.instOfNat
(nat_lit 8))))))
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.Air2Lean.Op.condBr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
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
(nat_lit 8)
(@_root_.instOfNat
(nat_lit 8))))
(@_root_.List.nil
@_root_.Air2Lean.Val))))))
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.arrayElemVal
(@_root_.Air2Lean.Val.agg
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 1)
(@_root_.instOfNat
(nat_lit 1))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 1)
(@_root_.instOfNat
(nat_lit 1))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 2)
(@_root_.instOfNat
(nat_lit 2))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 6)
(@_root_.instOfNat
(nat_lit 6))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 24)
(@_root_.instOfNat
(nat_lit 24))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 120)
(@_root_.instOfNat
(nat_lit 120))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 720)
(@_root_.instOfNat
(nat_lit 720))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 5040)
(@_root_.instOfNat
(nat_lit 5040))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))))))))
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
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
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
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7))))))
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
(nat_lit 64)
(@_root_.instOfNatNat
(nat_lit 64))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.int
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
@_root_.Air2Lean.Ty.bool
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.noreturn
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn (usize, usize) noreturn")
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.array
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
@_root_.Bool.false)
(@_root_.List.nil
@_root_.Air2Lean.Ty)))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Layout
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
"slices.factorial"
(@_root_.Option.some
@_root_.String
"root")
"slices.factorial"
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
"linux"
(@_root_.Option.some
@_root_.String
"[\"0.17.1\",\"x86_64-linux.5.10...7.2-gnu.2.31\",\"gnu\",\"znver4\",[\"64bit\",\"adx\",\"aes\",\"allow_light_256_bit\",\"avx\",\"avx2\",\"avx512bf16\",\"avx512bitalg\",\"avx512bw\",\"avx512cd\",\"avx512dq\",\"avx512f\",\"avx512ifma\",\"avx512vbmi\",\"avx512vbmi2\",\"avx512vl\",\"avx512vnni\",\"avx512vpopcntdq\",\"bmi\",\"bmi2\",\"branchfusion\",\"clflushopt\",\"clwb\",\"clzero\",\"cmov\",\"crc32\",\"cx16\",\"cx8\",\"f16c\",\"fast_15bytenop\",\"fast_bextr\",\"fast_dpwssd\",\"fast_imm16\",\"fast_lzcnt\",\"fast_movbe\",\"fast_scalar_fsqrt\",\"fast_scalar_shift_masks\",\"fast_variable_perlane_shuffle\",\"fast_vector_fsqrt\",\"fma\",\"fsgsbase\",\"fsrm\",\"fxsr\",\"gfni\",\"idivq_to_divl\",\"invpcid\",\"lzcnt\",\"macrofusion\",\"mmx\",\"movbe\",\"mwaitx\",\"nopl\",\"pclmul\",\"pku\",\"popcnt\",\"prfchw\",\"rdpid\",\"rdpru\",\"rdrnd\",\"rdseed\",\"sahf\",\"sbb_dep_breaking\",\"sha\",\"shstk\",\"smap\",\"smep\",\"sse\",\"sse2\",\"sse3\",\"sse4_1\",\"sse4_2\",\"sse4a\",\"ssse3\",\"vaes\",\"vpclmulqdq\",\"vzeroupper\",\"wbnoinvd\",\"x87\",\"xsave\",\"xsavec\",\"xsaveopt\",\"xsaves\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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
(@_root_.Air2Lean.NameBlocks.mk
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
"slices.Color"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat))))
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
"Empty"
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
"TooLong"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))))))

noncomputable def source_8 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_17_1
"x86_64"
"linux"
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
"64bit"
(@_root_.List.cons
@_root_.String
"adx"
(@_root_.List.cons
@_root_.String
"aes"
(@_root_.List.cons
@_root_.String
"allow_light_256_bit"
(@_root_.List.cons
@_root_.String
"avx"
(@_root_.List.cons
@_root_.String
"avx2"
(@_root_.List.cons
@_root_.String
"avx512bf16"
(@_root_.List.cons
@_root_.String
"avx512bitalg"
(@_root_.List.cons
@_root_.String
"avx512bw"
(@_root_.List.cons
@_root_.String
"avx512cd"
(@_root_.List.cons
@_root_.String
"avx512dq"
(@_root_.List.cons
@_root_.String
"avx512f"
(@_root_.List.cons
@_root_.String
"avx512ifma"
(@_root_.List.cons
@_root_.String
"avx512vbmi"
(@_root_.List.cons
@_root_.String
"avx512vbmi2"
(@_root_.List.cons
@_root_.String
"avx512vl"
(@_root_.List.cons
@_root_.String
"avx512vnni"
(@_root_.List.cons
@_root_.String
"avx512vpopcntdq"
(@_root_.List.cons
@_root_.String
"bmi"
(@_root_.List.cons
@_root_.String
"bmi2"
(@_root_.List.cons
@_root_.String
"branchfusion"
(@_root_.List.cons
@_root_.String
"clflushopt"
(@_root_.List.cons
@_root_.String
"clwb"
(@_root_.List.cons
@_root_.String
"clzero"
(@_root_.List.cons
@_root_.String
"cmov"
(@_root_.List.cons
@_root_.String
"crc32"
(@_root_.List.cons
@_root_.String
"cx16"
(@_root_.List.cons
@_root_.String
"cx8"
(@_root_.List.cons
@_root_.String
"f16c"
(@_root_.List.cons
@_root_.String
"fast_15bytenop"
(@_root_.List.cons
@_root_.String
"fast_bextr"
(@_root_.List.cons
@_root_.String
"fast_dpwssd"
(@_root_.List.cons
@_root_.String
"fast_imm16"
(@_root_.List.cons
@_root_.String
"fast_lzcnt"
(@_root_.List.cons
@_root_.String
"fast_movbe"
(@_root_.List.cons
@_root_.String
"fast_scalar_fsqrt"
(@_root_.List.cons
@_root_.String
"fast_scalar_shift_masks"
(@_root_.List.cons
@_root_.String
"fast_variable_perlane_shuffle"
(@_root_.List.cons
@_root_.String
"fast_vector_fsqrt"
(@_root_.List.cons
@_root_.String
"fma"
(@_root_.List.cons
@_root_.String
"fsgsbase"
(@_root_.List.cons
@_root_.String
"fsrm"
(@_root_.List.cons
@_root_.String
"fxsr"
(@_root_.List.cons
@_root_.String
"gfni"
(@_root_.List.cons
@_root_.String
"idivq_to_divl"
(@_root_.List.cons
@_root_.String
"invpcid"
(@_root_.List.cons
@_root_.String
"lzcnt"
(@_root_.List.cons
@_root_.String
"macrofusion"
(@_root_.List.cons
@_root_.String
"mmx"
(@_root_.List.cons
@_root_.String
"movbe"
(@_root_.List.cons
@_root_.String
"mwaitx"
(@_root_.List.cons
@_root_.String
"nopl"
(@_root_.List.cons
@_root_.String
"pclmul"
(@_root_.List.cons
@_root_.String
"pku"
(@_root_.List.cons
@_root_.String
"popcnt"
(@_root_.List.cons
@_root_.String
"prfchw"
(@_root_.List.cons
@_root_.String
"rdpid"
(@_root_.List.cons
@_root_.String
"rdpru"
(@_root_.List.cons
@_root_.String
"rdrnd"
(@_root_.List.cons
@_root_.String
"rdseed"
(@_root_.List.cons
@_root_.String
"sahf"
(@_root_.List.cons
@_root_.String
"sbb_dep_breaking"
(@_root_.List.cons
@_root_.String
"sha"
(@_root_.List.cons
@_root_.String
"shstk"
(@_root_.List.cons
@_root_.String
"smap"
(@_root_.List.cons
@_root_.String
"smep"
(@_root_.List.cons
@_root_.String
"sse"
(@_root_.List.cons
@_root_.String
"sse2"
(@_root_.List.cons
@_root_.String
"sse3"
(@_root_.List.cons
@_root_.String
"sse4_1"
(@_root_.List.cons
@_root_.String
"sse4_2"
(@_root_.List.cons
@_root_.String
"sse4a"
(@_root_.List.cons
@_root_.String
"ssse3"
(@_root_.List.cons
@_root_.String
"vaes"
(@_root_.List.cons
@_root_.String
"vpclmulqdq"
(@_root_.List.cons
@_root_.String
"vzeroupper"
(@_root_.List.cons
@_root_.String
"wbnoinvd"
(@_root_.List.cons
@_root_.String
"x87"
(@_root_.List.cons
@_root_.String
"xsave"
(@_root_.List.cons
@_root_.String
"xsavec"
(@_root_.List.cons
@_root_.String
"xsaveopt"
(@_root_.List.cons
@_root_.String
"xsaves"
(@_root_.List.nil
@_root_.String))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
(@_root_.Option.some
@_root_.Bool
@_root_.Bool.false)
@_root_.Air2Lean.FloatSemantics.ieee)
"slices.failName"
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
(@_root_.Air2Lean.Op.block
(@_root_.List.toArray
@_root_.Air2Lean.Inst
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
(@_root_.Air2Lean.Op.cmp
@_root_.Air2Lean.CmpOp.eq
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.condBr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Val.err
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
"Empty")))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Val.err
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
"TooLong")))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))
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
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"e")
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
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13)))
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
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.errorName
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
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14)))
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
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.bitcast
@_root_.Bool.false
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Ty
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.int
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"slice"
@_root_.Bool.true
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
(@_root_.Air2Lean.Ty.errorSet
(@_root_.Option.some
(@_root_.Array
@_root_.String)
(@_root_.List.toArray
@_root_.String
(@_root_.List.cons
@_root_.String
"Empty"
(@_root_.List.cons
@_root_.String
"TooLong"
(@_root_.List.nil
@_root_.String))))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.bool
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.noreturn
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.errorSet
(@_root_.Option.none
(@_root_.Array
@_root_.String)))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"slice"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.List.nil
@_root_.Air2Lean.Ty))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Layout
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
@_root_.Bool.true
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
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
(@_root_.List.nil
@_root_.Air2Lean.Layout))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Global
(@_root_.List.nil
@_root_.Air2Lean.Global))
(@_root_.List.toArray
@_root_.Air2Lean.Identity.Record
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"slices.failName"
(@_root_.Option.some
@_root_.String
"root")
"slices.failName"
(@_root_.Option.none
@_root_.String))
(@_root_.List.nil
@_root_.Air2Lean.Identity.Record)))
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
"linux"
(@_root_.Option.some
@_root_.String
"[\"0.17.1\",\"x86_64-linux.5.10...7.2-gnu.2.31\",\"gnu\",\"znver4\",[\"64bit\",\"adx\",\"aes\",\"allow_light_256_bit\",\"avx\",\"avx2\",\"avx512bf16\",\"avx512bitalg\",\"avx512bw\",\"avx512cd\",\"avx512dq\",\"avx512f\",\"avx512ifma\",\"avx512vbmi\",\"avx512vbmi2\",\"avx512vl\",\"avx512vnni\",\"avx512vpopcntdq\",\"bmi\",\"bmi2\",\"branchfusion\",\"clflushopt\",\"clwb\",\"clzero\",\"cmov\",\"crc32\",\"cx16\",\"cx8\",\"f16c\",\"fast_15bytenop\",\"fast_bextr\",\"fast_dpwssd\",\"fast_imm16\",\"fast_lzcnt\",\"fast_movbe\",\"fast_scalar_fsqrt\",\"fast_scalar_shift_masks\",\"fast_variable_perlane_shuffle\",\"fast_vector_fsqrt\",\"fma\",\"fsgsbase\",\"fsrm\",\"fxsr\",\"gfni\",\"idivq_to_divl\",\"invpcid\",\"lzcnt\",\"macrofusion\",\"mmx\",\"movbe\",\"mwaitx\",\"nopl\",\"pclmul\",\"pku\",\"popcnt\",\"prfchw\",\"rdpid\",\"rdpru\",\"rdrnd\",\"rdseed\",\"sahf\",\"sbb_dep_breaking\",\"sha\",\"shstk\",\"smap\",\"smep\",\"sse\",\"sse2\",\"sse3\",\"sse4_1\",\"sse4_2\",\"sse4a\",\"ssse3\",\"vaes\",\"vpclmulqdq\",\"vzeroupper\",\"wbnoinvd\",\"x87\",\"xsave\",\"xsavec\",\"xsaveopt\",\"xsaves\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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
(@_root_.Air2Lean.NameBlocks.mk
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
"slices.Color"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat))))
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
"Empty"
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
"TooLong"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))))))

noncomputable def source_9 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_17_1
"x86_64"
"linux"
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
"64bit"
(@_root_.List.cons
@_root_.String
"adx"
(@_root_.List.cons
@_root_.String
"aes"
(@_root_.List.cons
@_root_.String
"allow_light_256_bit"
(@_root_.List.cons
@_root_.String
"avx"
(@_root_.List.cons
@_root_.String
"avx2"
(@_root_.List.cons
@_root_.String
"avx512bf16"
(@_root_.List.cons
@_root_.String
"avx512bitalg"
(@_root_.List.cons
@_root_.String
"avx512bw"
(@_root_.List.cons
@_root_.String
"avx512cd"
(@_root_.List.cons
@_root_.String
"avx512dq"
(@_root_.List.cons
@_root_.String
"avx512f"
(@_root_.List.cons
@_root_.String
"avx512ifma"
(@_root_.List.cons
@_root_.String
"avx512vbmi"
(@_root_.List.cons
@_root_.String
"avx512vbmi2"
(@_root_.List.cons
@_root_.String
"avx512vl"
(@_root_.List.cons
@_root_.String
"avx512vnni"
(@_root_.List.cons
@_root_.String
"avx512vpopcntdq"
(@_root_.List.cons
@_root_.String
"bmi"
(@_root_.List.cons
@_root_.String
"bmi2"
(@_root_.List.cons
@_root_.String
"branchfusion"
(@_root_.List.cons
@_root_.String
"clflushopt"
(@_root_.List.cons
@_root_.String
"clwb"
(@_root_.List.cons
@_root_.String
"clzero"
(@_root_.List.cons
@_root_.String
"cmov"
(@_root_.List.cons
@_root_.String
"crc32"
(@_root_.List.cons
@_root_.String
"cx16"
(@_root_.List.cons
@_root_.String
"cx8"
(@_root_.List.cons
@_root_.String
"f16c"
(@_root_.List.cons
@_root_.String
"fast_15bytenop"
(@_root_.List.cons
@_root_.String
"fast_bextr"
(@_root_.List.cons
@_root_.String
"fast_dpwssd"
(@_root_.List.cons
@_root_.String
"fast_imm16"
(@_root_.List.cons
@_root_.String
"fast_lzcnt"
(@_root_.List.cons
@_root_.String
"fast_movbe"
(@_root_.List.cons
@_root_.String
"fast_scalar_fsqrt"
(@_root_.List.cons
@_root_.String
"fast_scalar_shift_masks"
(@_root_.List.cons
@_root_.String
"fast_variable_perlane_shuffle"
(@_root_.List.cons
@_root_.String
"fast_vector_fsqrt"
(@_root_.List.cons
@_root_.String
"fma"
(@_root_.List.cons
@_root_.String
"fsgsbase"
(@_root_.List.cons
@_root_.String
"fsrm"
(@_root_.List.cons
@_root_.String
"fxsr"
(@_root_.List.cons
@_root_.String
"gfni"
(@_root_.List.cons
@_root_.String
"idivq_to_divl"
(@_root_.List.cons
@_root_.String
"invpcid"
(@_root_.List.cons
@_root_.String
"lzcnt"
(@_root_.List.cons
@_root_.String
"macrofusion"
(@_root_.List.cons
@_root_.String
"mmx"
(@_root_.List.cons
@_root_.String
"movbe"
(@_root_.List.cons
@_root_.String
"mwaitx"
(@_root_.List.cons
@_root_.String
"nopl"
(@_root_.List.cons
@_root_.String
"pclmul"
(@_root_.List.cons
@_root_.String
"pku"
(@_root_.List.cons
@_root_.String
"popcnt"
(@_root_.List.cons
@_root_.String
"prfchw"
(@_root_.List.cons
@_root_.String
"rdpid"
(@_root_.List.cons
@_root_.String
"rdpru"
(@_root_.List.cons
@_root_.String
"rdrnd"
(@_root_.List.cons
@_root_.String
"rdseed"
(@_root_.List.cons
@_root_.String
"sahf"
(@_root_.List.cons
@_root_.String
"sbb_dep_breaking"
(@_root_.List.cons
@_root_.String
"sha"
(@_root_.List.cons
@_root_.String
"shstk"
(@_root_.List.cons
@_root_.String
"smap"
(@_root_.List.cons
@_root_.String
"smep"
(@_root_.List.cons
@_root_.String
"sse"
(@_root_.List.cons
@_root_.String
"sse2"
(@_root_.List.cons
@_root_.String
"sse3"
(@_root_.List.cons
@_root_.String
"sse4_1"
(@_root_.List.cons
@_root_.String
"sse4_2"
(@_root_.List.cons
@_root_.String
"sse4a"
(@_root_.List.cons
@_root_.String
"ssse3"
(@_root_.List.cons
@_root_.String
"vaes"
(@_root_.List.cons
@_root_.String
"vpclmulqdq"
(@_root_.List.cons
@_root_.String
"vzeroupper"
(@_root_.List.cons
@_root_.String
"wbnoinvd"
(@_root_.List.cons
@_root_.String
"x87"
(@_root_.List.cons
@_root_.String
"xsave"
(@_root_.List.cons
@_root_.String
"xsavec"
(@_root_.List.cons
@_root_.String
"xsaveopt"
(@_root_.List.cons
@_root_.String
"xsaves"
(@_root_.List.nil
@_root_.String))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
(@_root_.Option.some
@_root_.Bool
@_root_.Bool.false)
@_root_.Air2Lean.FloatSemantics.ieee)
"slices.fill"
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.List.nil
@_root_.Nat))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.Air2Lean.Op.sliceLen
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.memset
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.Air2Lean.Op.ret
@_root_.Air2Lean.Val.void))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Ty
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"slice"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.int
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
(@_root_.List.nil
@_root_.Air2Lean.Ty)))))))
(@_root_.List.toArray
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.nil
@_root_.Air2Lean.Layout)))))))
(@_root_.List.toArray
@_root_.Air2Lean.Global
(@_root_.List.nil
@_root_.Air2Lean.Global))
(@_root_.List.toArray
@_root_.Air2Lean.Identity.Record
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"slices.fill"
(@_root_.Option.some
@_root_.String
"root")
"slices.fill"
(@_root_.Option.none
@_root_.String))
(@_root_.List.nil
@_root_.Air2Lean.Identity.Record)))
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
"linux"
(@_root_.Option.some
@_root_.String
"[\"0.17.1\",\"x86_64-linux.5.10...7.2-gnu.2.31\",\"gnu\",\"znver4\",[\"64bit\",\"adx\",\"aes\",\"allow_light_256_bit\",\"avx\",\"avx2\",\"avx512bf16\",\"avx512bitalg\",\"avx512bw\",\"avx512cd\",\"avx512dq\",\"avx512f\",\"avx512ifma\",\"avx512vbmi\",\"avx512vbmi2\",\"avx512vl\",\"avx512vnni\",\"avx512vpopcntdq\",\"bmi\",\"bmi2\",\"branchfusion\",\"clflushopt\",\"clwb\",\"clzero\",\"cmov\",\"crc32\",\"cx16\",\"cx8\",\"f16c\",\"fast_15bytenop\",\"fast_bextr\",\"fast_dpwssd\",\"fast_imm16\",\"fast_lzcnt\",\"fast_movbe\",\"fast_scalar_fsqrt\",\"fast_scalar_shift_masks\",\"fast_variable_perlane_shuffle\",\"fast_vector_fsqrt\",\"fma\",\"fsgsbase\",\"fsrm\",\"fxsr\",\"gfni\",\"idivq_to_divl\",\"invpcid\",\"lzcnt\",\"macrofusion\",\"mmx\",\"movbe\",\"mwaitx\",\"nopl\",\"pclmul\",\"pku\",\"popcnt\",\"prfchw\",\"rdpid\",\"rdpru\",\"rdrnd\",\"rdseed\",\"sahf\",\"sbb_dep_breaking\",\"sha\",\"shstk\",\"smap\",\"smep\",\"sse\",\"sse2\",\"sse3\",\"sse4_1\",\"sse4_2\",\"sse4a\",\"ssse3\",\"vaes\",\"vpclmulqdq\",\"vzeroupper\",\"wbnoinvd\",\"x87\",\"xsave\",\"xsavec\",\"xsaveopt\",\"xsaves\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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
(@_root_.Air2Lean.NameBlocks.mk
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
"slices.Color"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat))))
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
"Empty"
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
"TooLong"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))))))

noncomputable def source_10 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_17_1
"x86_64"
"linux"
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
"64bit"
(@_root_.List.cons
@_root_.String
"adx"
(@_root_.List.cons
@_root_.String
"aes"
(@_root_.List.cons
@_root_.String
"allow_light_256_bit"
(@_root_.List.cons
@_root_.String
"avx"
(@_root_.List.cons
@_root_.String
"avx2"
(@_root_.List.cons
@_root_.String
"avx512bf16"
(@_root_.List.cons
@_root_.String
"avx512bitalg"
(@_root_.List.cons
@_root_.String
"avx512bw"
(@_root_.List.cons
@_root_.String
"avx512cd"
(@_root_.List.cons
@_root_.String
"avx512dq"
(@_root_.List.cons
@_root_.String
"avx512f"
(@_root_.List.cons
@_root_.String
"avx512ifma"
(@_root_.List.cons
@_root_.String
"avx512vbmi"
(@_root_.List.cons
@_root_.String
"avx512vbmi2"
(@_root_.List.cons
@_root_.String
"avx512vl"
(@_root_.List.cons
@_root_.String
"avx512vnni"
(@_root_.List.cons
@_root_.String
"avx512vpopcntdq"
(@_root_.List.cons
@_root_.String
"bmi"
(@_root_.List.cons
@_root_.String
"bmi2"
(@_root_.List.cons
@_root_.String
"branchfusion"
(@_root_.List.cons
@_root_.String
"clflushopt"
(@_root_.List.cons
@_root_.String
"clwb"
(@_root_.List.cons
@_root_.String
"clzero"
(@_root_.List.cons
@_root_.String
"cmov"
(@_root_.List.cons
@_root_.String
"crc32"
(@_root_.List.cons
@_root_.String
"cx16"
(@_root_.List.cons
@_root_.String
"cx8"
(@_root_.List.cons
@_root_.String
"f16c"
(@_root_.List.cons
@_root_.String
"fast_15bytenop"
(@_root_.List.cons
@_root_.String
"fast_bextr"
(@_root_.List.cons
@_root_.String
"fast_dpwssd"
(@_root_.List.cons
@_root_.String
"fast_imm16"
(@_root_.List.cons
@_root_.String
"fast_lzcnt"
(@_root_.List.cons
@_root_.String
"fast_movbe"
(@_root_.List.cons
@_root_.String
"fast_scalar_fsqrt"
(@_root_.List.cons
@_root_.String
"fast_scalar_shift_masks"
(@_root_.List.cons
@_root_.String
"fast_variable_perlane_shuffle"
(@_root_.List.cons
@_root_.String
"fast_vector_fsqrt"
(@_root_.List.cons
@_root_.String
"fma"
(@_root_.List.cons
@_root_.String
"fsgsbase"
(@_root_.List.cons
@_root_.String
"fsrm"
(@_root_.List.cons
@_root_.String
"fxsr"
(@_root_.List.cons
@_root_.String
"gfni"
(@_root_.List.cons
@_root_.String
"idivq_to_divl"
(@_root_.List.cons
@_root_.String
"invpcid"
(@_root_.List.cons
@_root_.String
"lzcnt"
(@_root_.List.cons
@_root_.String
"macrofusion"
(@_root_.List.cons
@_root_.String
"mmx"
(@_root_.List.cons
@_root_.String
"movbe"
(@_root_.List.cons
@_root_.String
"mwaitx"
(@_root_.List.cons
@_root_.String
"nopl"
(@_root_.List.cons
@_root_.String
"pclmul"
(@_root_.List.cons
@_root_.String
"pku"
(@_root_.List.cons
@_root_.String
"popcnt"
(@_root_.List.cons
@_root_.String
"prfchw"
(@_root_.List.cons
@_root_.String
"rdpid"
(@_root_.List.cons
@_root_.String
"rdpru"
(@_root_.List.cons
@_root_.String
"rdrnd"
(@_root_.List.cons
@_root_.String
"rdseed"
(@_root_.List.cons
@_root_.String
"sahf"
(@_root_.List.cons
@_root_.String
"sbb_dep_breaking"
(@_root_.List.cons
@_root_.String
"sha"
(@_root_.List.cons
@_root_.String
"shstk"
(@_root_.List.cons
@_root_.String
"smap"
(@_root_.List.cons
@_root_.String
"smep"
(@_root_.List.cons
@_root_.String
"sse"
(@_root_.List.cons
@_root_.String
"sse2"
(@_root_.List.cons
@_root_.String
"sse3"
(@_root_.List.cons
@_root_.String
"sse4_1"
(@_root_.List.cons
@_root_.String
"sse4_2"
(@_root_.List.cons
@_root_.String
"sse4a"
(@_root_.List.cons
@_root_.String
"ssse3"
(@_root_.List.cons
@_root_.String
"vaes"
(@_root_.List.cons
@_root_.String
"vpclmulqdq"
(@_root_.List.cons
@_root_.String
"vzeroupper"
(@_root_.List.cons
@_root_.String
"wbnoinvd"
(@_root_.List.cons
@_root_.String
"x87"
(@_root_.List.cons
@_root_.String
"xsave"
(@_root_.List.cons
@_root_.String
"xsavec"
(@_root_.List.cons
@_root_.String
"xsaveopt"
(@_root_.List.cons
@_root_.String
"xsaves"
(@_root_.List.nil
@_root_.String))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
(@_root_.Option.some
@_root_.Bool
@_root_.Bool.false)
@_root_.Air2Lean.FloatSemantics.ieee)
"slices.indexOfScalar"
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
(nat_lit 23)
(@_root_.instOfNatNat
(nat_lit 23)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.Air2Lean.Op.bitcast
@_root_.Bool.false
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5))))))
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.cmp
@_root_.Air2Lean.CmpOp.lt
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
(nat_lit 12)
(@_root_.instOfNat
(nat_lit 12))))))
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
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
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.ptrElemVal
(@_root_.Air2Lean.Val.ptrConst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5))))))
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"x")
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
(nat_lit 25)
(@_root_.instOfNatNat
(nat_lit 25)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"i")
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
(nat_lit 26)
(@_root_.instOfNatNat
(nat_lit 26)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.cmp
@_root_.Air2Lean.CmpOp.eq
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10))))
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.condBr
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
(nat_lit 27)
(@_root_.instOfNatNat
(nat_lit 27)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.wrapOptional
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5))))))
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
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))
(@_root_.List.toArray
@_root_.Air2Lean.Inst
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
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
@_root_.Air2Lean.Inst))))))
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(nat_lit 29)
(@_root_.instOfNatNat
(nat_lit 29)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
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
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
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
@_root_.Air2Lean.Inst)))))))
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.Air2Lean.Op.arith
@_root_.Air2Lean.ArithOp.add
@_root_.Air2Lean.Mode.unchecked
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5))))
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
(nat_lit 20)
(@_root_.instOfNatNat
(nat_lit 20)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.repeat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.optNull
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
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.optional
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))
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
@_root_.Air2Lean.Ty.void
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
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.array
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
@_root_.Bool.true)
(@_root_.List.nil
@_root_.Air2Lean.Ty)))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Layout
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
(@_root_.Air2Lean.Layout.mk
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13))))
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
@_root_.Bool.true
(@_root_.Option.none
@_root_.Nat)
(@_root_.Option.some
@_root_.Air2Lean.SentinelItem
(@_root_.Air2Lean.SentinelItem.int
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 0)
(@_root_.instOfNat
(nat_lit 0)))))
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
(@_root_.List.nil
@_root_.Air2Lean.Layout)))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Global
(@_root_.List.cons
@_root_.Air2Lean.Global
(@_root_.Air2Lean.Global.mk
(@_root_.Option.none
@_root_.String)
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
@_root_.Bool.true
@_root_.Bool.false
@_root_.Bool.false
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.agg
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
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
(nat_lit 104)
(@_root_.instOfNat
(nat_lit 104))))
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
(nat_lit 101)
(@_root_.instOfNat
(nat_lit 101))))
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
(nat_lit 108)
(@_root_.instOfNat
(nat_lit 108))))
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
(nat_lit 108)
(@_root_.instOfNat
(nat_lit 108))))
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
(nat_lit 111)
(@_root_.instOfNat
(nat_lit 111))))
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
(nat_lit 44)
(@_root_.instOfNat
(nat_lit 44))))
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
(nat_lit 32)
(@_root_.instOfNat
(nat_lit 32))))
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
(nat_lit 119)
(@_root_.instOfNat
(nat_lit 119))))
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
(nat_lit 111)
(@_root_.instOfNat
(nat_lit 111))))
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
(nat_lit 114)
(@_root_.instOfNat
(nat_lit 114))))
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
(nat_lit 108)
(@_root_.instOfNat
(nat_lit 108))))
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
(nat_lit 100)
(@_root_.instOfNat
(nat_lit 100))))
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
@_root_.Air2Lean.Val)))))))))))))))))
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
(@_root_.Option.none
@_root_.Nat)
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
(@_root_.List.nil
@_root_.Air2Lean.Global)))
(@_root_.List.toArray
@_root_.Air2Lean.Identity.Record
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"slices.indexOfScalar"
(@_root_.Option.some
@_root_.String
"root")
"slices.indexOfScalar"
(@_root_.Option.none
@_root_.String))
(@_root_.List.nil
@_root_.Air2Lean.Identity.Record)))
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
"linux"
(@_root_.Option.some
@_root_.String
"[\"0.17.1\",\"x86_64-linux.5.10...7.2-gnu.2.31\",\"gnu\",\"znver4\",[\"64bit\",\"adx\",\"aes\",\"allow_light_256_bit\",\"avx\",\"avx2\",\"avx512bf16\",\"avx512bitalg\",\"avx512bw\",\"avx512cd\",\"avx512dq\",\"avx512f\",\"avx512ifma\",\"avx512vbmi\",\"avx512vbmi2\",\"avx512vl\",\"avx512vnni\",\"avx512vpopcntdq\",\"bmi\",\"bmi2\",\"branchfusion\",\"clflushopt\",\"clwb\",\"clzero\",\"cmov\",\"crc32\",\"cx16\",\"cx8\",\"f16c\",\"fast_15bytenop\",\"fast_bextr\",\"fast_dpwssd\",\"fast_imm16\",\"fast_lzcnt\",\"fast_movbe\",\"fast_scalar_fsqrt\",\"fast_scalar_shift_masks\",\"fast_variable_perlane_shuffle\",\"fast_vector_fsqrt\",\"fma\",\"fsgsbase\",\"fsrm\",\"fxsr\",\"gfni\",\"idivq_to_divl\",\"invpcid\",\"lzcnt\",\"macrofusion\",\"mmx\",\"movbe\",\"mwaitx\",\"nopl\",\"pclmul\",\"pku\",\"popcnt\",\"prfchw\",\"rdpid\",\"rdpru\",\"rdrnd\",\"rdseed\",\"sahf\",\"sbb_dep_breaking\",\"sha\",\"shstk\",\"smap\",\"smep\",\"sse\",\"sse2\",\"sse3\",\"sse4_1\",\"sse4_2\",\"sse4a\",\"ssse3\",\"vaes\",\"vpclmulqdq\",\"vzeroupper\",\"wbnoinvd\",\"x87\",\"xsave\",\"xsavec\",\"xsaveopt\",\"xsaves\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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
(@_root_.Air2Lean.NameBlocks.mk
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
"slices.Color"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat))))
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
"Empty"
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
"TooLong"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))))))

noncomputable def source_11 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_17_1
"x86_64"
"linux"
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
"64bit"
(@_root_.List.cons
@_root_.String
"adx"
(@_root_.List.cons
@_root_.String
"aes"
(@_root_.List.cons
@_root_.String
"allow_light_256_bit"
(@_root_.List.cons
@_root_.String
"avx"
(@_root_.List.cons
@_root_.String
"avx2"
(@_root_.List.cons
@_root_.String
"avx512bf16"
(@_root_.List.cons
@_root_.String
"avx512bitalg"
(@_root_.List.cons
@_root_.String
"avx512bw"
(@_root_.List.cons
@_root_.String
"avx512cd"
(@_root_.List.cons
@_root_.String
"avx512dq"
(@_root_.List.cons
@_root_.String
"avx512f"
(@_root_.List.cons
@_root_.String
"avx512ifma"
(@_root_.List.cons
@_root_.String
"avx512vbmi"
(@_root_.List.cons
@_root_.String
"avx512vbmi2"
(@_root_.List.cons
@_root_.String
"avx512vl"
(@_root_.List.cons
@_root_.String
"avx512vnni"
(@_root_.List.cons
@_root_.String
"avx512vpopcntdq"
(@_root_.List.cons
@_root_.String
"bmi"
(@_root_.List.cons
@_root_.String
"bmi2"
(@_root_.List.cons
@_root_.String
"branchfusion"
(@_root_.List.cons
@_root_.String
"clflushopt"
(@_root_.List.cons
@_root_.String
"clwb"
(@_root_.List.cons
@_root_.String
"clzero"
(@_root_.List.cons
@_root_.String
"cmov"
(@_root_.List.cons
@_root_.String
"crc32"
(@_root_.List.cons
@_root_.String
"cx16"
(@_root_.List.cons
@_root_.String
"cx8"
(@_root_.List.cons
@_root_.String
"f16c"
(@_root_.List.cons
@_root_.String
"fast_15bytenop"
(@_root_.List.cons
@_root_.String
"fast_bextr"
(@_root_.List.cons
@_root_.String
"fast_dpwssd"
(@_root_.List.cons
@_root_.String
"fast_imm16"
(@_root_.List.cons
@_root_.String
"fast_lzcnt"
(@_root_.List.cons
@_root_.String
"fast_movbe"
(@_root_.List.cons
@_root_.String
"fast_scalar_fsqrt"
(@_root_.List.cons
@_root_.String
"fast_scalar_shift_masks"
(@_root_.List.cons
@_root_.String
"fast_variable_perlane_shuffle"
(@_root_.List.cons
@_root_.String
"fast_vector_fsqrt"
(@_root_.List.cons
@_root_.String
"fma"
(@_root_.List.cons
@_root_.String
"fsgsbase"
(@_root_.List.cons
@_root_.String
"fsrm"
(@_root_.List.cons
@_root_.String
"fxsr"
(@_root_.List.cons
@_root_.String
"gfni"
(@_root_.List.cons
@_root_.String
"idivq_to_divl"
(@_root_.List.cons
@_root_.String
"invpcid"
(@_root_.List.cons
@_root_.String
"lzcnt"
(@_root_.List.cons
@_root_.String
"macrofusion"
(@_root_.List.cons
@_root_.String
"mmx"
(@_root_.List.cons
@_root_.String
"movbe"
(@_root_.List.cons
@_root_.String
"mwaitx"
(@_root_.List.cons
@_root_.String
"nopl"
(@_root_.List.cons
@_root_.String
"pclmul"
(@_root_.List.cons
@_root_.String
"pku"
(@_root_.List.cons
@_root_.String
"popcnt"
(@_root_.List.cons
@_root_.String
"prfchw"
(@_root_.List.cons
@_root_.String
"rdpid"
(@_root_.List.cons
@_root_.String
"rdpru"
(@_root_.List.cons
@_root_.String
"rdrnd"
(@_root_.List.cons
@_root_.String
"rdseed"
(@_root_.List.cons
@_root_.String
"sahf"
(@_root_.List.cons
@_root_.String
"sbb_dep_breaking"
(@_root_.List.cons
@_root_.String
"sha"
(@_root_.List.cons
@_root_.String
"shstk"
(@_root_.List.cons
@_root_.String
"smap"
(@_root_.List.cons
@_root_.String
"smep"
(@_root_.List.cons
@_root_.String
"sse"
(@_root_.List.cons
@_root_.String
"sse2"
(@_root_.List.cons
@_root_.String
"sse3"
(@_root_.List.cons
@_root_.String
"sse4_1"
(@_root_.List.cons
@_root_.String
"sse4_2"
(@_root_.List.cons
@_root_.String
"sse4a"
(@_root_.List.cons
@_root_.String
"ssse3"
(@_root_.List.cons
@_root_.String
"vaes"
(@_root_.List.cons
@_root_.String
"vpclmulqdq"
(@_root_.List.cons
@_root_.String
"vzeroupper"
(@_root_.List.cons
@_root_.String
"wbnoinvd"
(@_root_.List.cons
@_root_.String
"x87"
(@_root_.List.cons
@_root_.String
"xsave"
(@_root_.List.cons
@_root_.String
"xsavec"
(@_root_.List.cons
@_root_.String
"xsaveopt"
(@_root_.List.cons
@_root_.String
"xsaves"
(@_root_.List.nil
@_root_.String))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
(@_root_.Option.some
@_root_.Bool
@_root_.Bool.false)
@_root_.Air2Lean.FloatSemantics.ieee)
"slices.lenOr"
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
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.Air2Lean.Op.isNonNull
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.Air2Lean.Op.condBr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.optPayload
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
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))))))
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.sliceLen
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))
(@_root_.List.toArray
@_root_.Air2Lean.Inst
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
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 0)
(@_root_.instOfNat
(nat_lit 0))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))
(@_root_.List.toArray
@_root_.Air2Lean.Ty
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.optional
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
(nat_lit 64)
(@_root_.instOfNatNat
(nat_lit 64))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.void
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.bool
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.noreturn
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"slice"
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
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.int
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8))))
(@_root_.List.nil
@_root_.Air2Lean.Ty))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.nil
@_root_.Air2Lean.Layout))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Global
(@_root_.List.nil
@_root_.Air2Lean.Global))
(@_root_.List.toArray
@_root_.Air2Lean.Identity.Record
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"slices.lenOr"
(@_root_.Option.some
@_root_.String
"root")
"slices.lenOr"
(@_root_.Option.none
@_root_.String))
(@_root_.List.nil
@_root_.Air2Lean.Identity.Record)))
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
"linux"
(@_root_.Option.some
@_root_.String
"[\"0.17.1\",\"x86_64-linux.5.10...7.2-gnu.2.31\",\"gnu\",\"znver4\",[\"64bit\",\"adx\",\"aes\",\"allow_light_256_bit\",\"avx\",\"avx2\",\"avx512bf16\",\"avx512bitalg\",\"avx512bw\",\"avx512cd\",\"avx512dq\",\"avx512f\",\"avx512ifma\",\"avx512vbmi\",\"avx512vbmi2\",\"avx512vl\",\"avx512vnni\",\"avx512vpopcntdq\",\"bmi\",\"bmi2\",\"branchfusion\",\"clflushopt\",\"clwb\",\"clzero\",\"cmov\",\"crc32\",\"cx16\",\"cx8\",\"f16c\",\"fast_15bytenop\",\"fast_bextr\",\"fast_dpwssd\",\"fast_imm16\",\"fast_lzcnt\",\"fast_movbe\",\"fast_scalar_fsqrt\",\"fast_scalar_shift_masks\",\"fast_variable_perlane_shuffle\",\"fast_vector_fsqrt\",\"fma\",\"fsgsbase\",\"fsrm\",\"fxsr\",\"gfni\",\"idivq_to_divl\",\"invpcid\",\"lzcnt\",\"macrofusion\",\"mmx\",\"movbe\",\"mwaitx\",\"nopl\",\"pclmul\",\"pku\",\"popcnt\",\"prfchw\",\"rdpid\",\"rdpru\",\"rdrnd\",\"rdseed\",\"sahf\",\"sbb_dep_breaking\",\"sha\",\"shstk\",\"smap\",\"smep\",\"sse\",\"sse2\",\"sse3\",\"sse4_1\",\"sse4_2\",\"sse4a\",\"ssse3\",\"vaes\",\"vpclmulqdq\",\"vzeroupper\",\"wbnoinvd\",\"x87\",\"xsave\",\"xsavec\",\"xsaveopt\",\"xsaves\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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
(@_root_.Air2Lean.NameBlocks.mk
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
"slices.Color"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat))))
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
"Empty"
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
"TooLong"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))))))

noncomputable def source_12 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_17_1
"x86_64"
"linux"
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
"64bit"
(@_root_.List.cons
@_root_.String
"adx"
(@_root_.List.cons
@_root_.String
"aes"
(@_root_.List.cons
@_root_.String
"allow_light_256_bit"
(@_root_.List.cons
@_root_.String
"avx"
(@_root_.List.cons
@_root_.String
"avx2"
(@_root_.List.cons
@_root_.String
"avx512bf16"
(@_root_.List.cons
@_root_.String
"avx512bitalg"
(@_root_.List.cons
@_root_.String
"avx512bw"
(@_root_.List.cons
@_root_.String
"avx512cd"
(@_root_.List.cons
@_root_.String
"avx512dq"
(@_root_.List.cons
@_root_.String
"avx512f"
(@_root_.List.cons
@_root_.String
"avx512ifma"
(@_root_.List.cons
@_root_.String
"avx512vbmi"
(@_root_.List.cons
@_root_.String
"avx512vbmi2"
(@_root_.List.cons
@_root_.String
"avx512vl"
(@_root_.List.cons
@_root_.String
"avx512vnni"
(@_root_.List.cons
@_root_.String
"avx512vpopcntdq"
(@_root_.List.cons
@_root_.String
"bmi"
(@_root_.List.cons
@_root_.String
"bmi2"
(@_root_.List.cons
@_root_.String
"branchfusion"
(@_root_.List.cons
@_root_.String
"clflushopt"
(@_root_.List.cons
@_root_.String
"clwb"
(@_root_.List.cons
@_root_.String
"clzero"
(@_root_.List.cons
@_root_.String
"cmov"
(@_root_.List.cons
@_root_.String
"crc32"
(@_root_.List.cons
@_root_.String
"cx16"
(@_root_.List.cons
@_root_.String
"cx8"
(@_root_.List.cons
@_root_.String
"f16c"
(@_root_.List.cons
@_root_.String
"fast_15bytenop"
(@_root_.List.cons
@_root_.String
"fast_bextr"
(@_root_.List.cons
@_root_.String
"fast_dpwssd"
(@_root_.List.cons
@_root_.String
"fast_imm16"
(@_root_.List.cons
@_root_.String
"fast_lzcnt"
(@_root_.List.cons
@_root_.String
"fast_movbe"
(@_root_.List.cons
@_root_.String
"fast_scalar_fsqrt"
(@_root_.List.cons
@_root_.String
"fast_scalar_shift_masks"
(@_root_.List.cons
@_root_.String
"fast_variable_perlane_shuffle"
(@_root_.List.cons
@_root_.String
"fast_vector_fsqrt"
(@_root_.List.cons
@_root_.String
"fma"
(@_root_.List.cons
@_root_.String
"fsgsbase"
(@_root_.List.cons
@_root_.String
"fsrm"
(@_root_.List.cons
@_root_.String
"fxsr"
(@_root_.List.cons
@_root_.String
"gfni"
(@_root_.List.cons
@_root_.String
"idivq_to_divl"
(@_root_.List.cons
@_root_.String
"invpcid"
(@_root_.List.cons
@_root_.String
"lzcnt"
(@_root_.List.cons
@_root_.String
"macrofusion"
(@_root_.List.cons
@_root_.String
"mmx"
(@_root_.List.cons
@_root_.String
"movbe"
(@_root_.List.cons
@_root_.String
"mwaitx"
(@_root_.List.cons
@_root_.String
"nopl"
(@_root_.List.cons
@_root_.String
"pclmul"
(@_root_.List.cons
@_root_.String
"pku"
(@_root_.List.cons
@_root_.String
"popcnt"
(@_root_.List.cons
@_root_.String
"prfchw"
(@_root_.List.cons
@_root_.String
"rdpid"
(@_root_.List.cons
@_root_.String
"rdpru"
(@_root_.List.cons
@_root_.String
"rdrnd"
(@_root_.List.cons
@_root_.String
"rdseed"
(@_root_.List.cons
@_root_.String
"sahf"
(@_root_.List.cons
@_root_.String
"sbb_dep_breaking"
(@_root_.List.cons
@_root_.String
"sha"
(@_root_.List.cons
@_root_.String
"shstk"
(@_root_.List.cons
@_root_.String
"smap"
(@_root_.List.cons
@_root_.String
"smep"
(@_root_.List.cons
@_root_.String
"sse"
(@_root_.List.cons
@_root_.String
"sse2"
(@_root_.List.cons
@_root_.String
"sse3"
(@_root_.List.cons
@_root_.String
"sse4_1"
(@_root_.List.cons
@_root_.String
"sse4_2"
(@_root_.List.cons
@_root_.String
"sse4a"
(@_root_.List.cons
@_root_.String
"ssse3"
(@_root_.List.cons
@_root_.String
"vaes"
(@_root_.List.cons
@_root_.String
"vpclmulqdq"
(@_root_.List.cons
@_root_.String
"vzeroupper"
(@_root_.List.cons
@_root_.String
"wbnoinvd"
(@_root_.List.cons
@_root_.String
"x87"
(@_root_.List.cons
@_root_.String
"xsave"
(@_root_.List.cons
@_root_.String
"xsavec"
(@_root_.List.cons
@_root_.String
"xsaveopt"
(@_root_.List.cons
@_root_.String
"xsaves"
(@_root_.List.nil
@_root_.String))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
(@_root_.Option.some
@_root_.Bool
@_root_.Bool.false)
@_root_.Air2Lean.FloatSemantics.ieee)
"slices.localArr"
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
(@_root_.Air2Lean.Val.agg
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 1)
(@_root_.instOfNat
(nat_lit 1))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 2)
(@_root_.instOfNat
(nat_lit 2))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 3)
(@_root_.instOfNat
(nat_lit 3))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 4)
(@_root_.instOfNat
(nat_lit 4))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))))))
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
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"a")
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
(nat_lit 20)
(@_root_.instOfNatNat
(nat_lit 20)))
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.div
@_root_.Air2Lean.DivOp.rem
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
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
(nat_lit 21)
(@_root_.instOfNatNat
(nat_lit 21)))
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.cmp
@_root_.Air2Lean.CmpOp.lt
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3))))
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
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
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.Air2Lean.Op.condBr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))
(@_root_.List.toArray
@_root_.Air2Lean.Inst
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
@_root_.Air2Lean.Inst)))
(@_root_.List.toArray
@_root_.Air2Lean.Inst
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3))))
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
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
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
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.elemPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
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
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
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
(nat_lit 22)
(@_root_.instOfNatNat
(nat_lit 22)))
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
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.arith
@_root_.Air2Lean.ArithOp.add
@_root_.Air2Lean.Mode.checked
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11))))
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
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
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10))))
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
(nat_lit 23)
(@_root_.instOfNatNat
(nat_lit 23)))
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
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.ptrElemVal
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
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
(nat_lit 24)
(@_root_.instOfNatNat
(nat_lit 24)))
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
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.ptrElemVal
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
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
(nat_lit 25)
(@_root_.instOfNatNat
(nat_lit 25)))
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.arith
@_root_.Air2Lean.ArithOp.add
@_root_.Air2Lean.Mode.checked
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14))))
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
(nat_lit 26)
(@_root_.instOfNatNat
(nat_lit 26)))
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
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))))))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Ty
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
(@_root_.Air2Lean.Ty.int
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
@_root_.Bool.false)
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.bool
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.noreturn
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn (usize, usize) noreturn")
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
(@_root_.List.nil
@_root_.Air2Lean.Ty)))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Layout
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
"slices.localArr"
(@_root_.Option.some
@_root_.String
"root")
"slices.localArr"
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
"linux"
(@_root_.Option.some
@_root_.String
"[\"0.17.1\",\"x86_64-linux.5.10...7.2-gnu.2.31\",\"gnu\",\"znver4\",[\"64bit\",\"adx\",\"aes\",\"allow_light_256_bit\",\"avx\",\"avx2\",\"avx512bf16\",\"avx512bitalg\",\"avx512bw\",\"avx512cd\",\"avx512dq\",\"avx512f\",\"avx512ifma\",\"avx512vbmi\",\"avx512vbmi2\",\"avx512vl\",\"avx512vnni\",\"avx512vpopcntdq\",\"bmi\",\"bmi2\",\"branchfusion\",\"clflushopt\",\"clwb\",\"clzero\",\"cmov\",\"crc32\",\"cx16\",\"cx8\",\"f16c\",\"fast_15bytenop\",\"fast_bextr\",\"fast_dpwssd\",\"fast_imm16\",\"fast_lzcnt\",\"fast_movbe\",\"fast_scalar_fsqrt\",\"fast_scalar_shift_masks\",\"fast_variable_perlane_shuffle\",\"fast_vector_fsqrt\",\"fma\",\"fsgsbase\",\"fsrm\",\"fxsr\",\"gfni\",\"idivq_to_divl\",\"invpcid\",\"lzcnt\",\"macrofusion\",\"mmx\",\"movbe\",\"mwaitx\",\"nopl\",\"pclmul\",\"pku\",\"popcnt\",\"prfchw\",\"rdpid\",\"rdpru\",\"rdrnd\",\"rdseed\",\"sahf\",\"sbb_dep_breaking\",\"sha\",\"shstk\",\"smap\",\"smep\",\"sse\",\"sse2\",\"sse3\",\"sse4_1\",\"sse4_2\",\"sse4a\",\"ssse3\",\"vaes\",\"vpclmulqdq\",\"vzeroupper\",\"wbnoinvd\",\"x87\",\"xsave\",\"xsavec\",\"xsaveopt\",\"xsaves\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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
(@_root_.Air2Lean.NameBlocks.mk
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
"slices.Color"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat))))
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
"Empty"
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
"TooLong"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))))))

noncomputable def source_13 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_17_1
"x86_64"
"linux"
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
"64bit"
(@_root_.List.cons
@_root_.String
"adx"
(@_root_.List.cons
@_root_.String
"aes"
(@_root_.List.cons
@_root_.String
"allow_light_256_bit"
(@_root_.List.cons
@_root_.String
"avx"
(@_root_.List.cons
@_root_.String
"avx2"
(@_root_.List.cons
@_root_.String
"avx512bf16"
(@_root_.List.cons
@_root_.String
"avx512bitalg"
(@_root_.List.cons
@_root_.String
"avx512bw"
(@_root_.List.cons
@_root_.String
"avx512cd"
(@_root_.List.cons
@_root_.String
"avx512dq"
(@_root_.List.cons
@_root_.String
"avx512f"
(@_root_.List.cons
@_root_.String
"avx512ifma"
(@_root_.List.cons
@_root_.String
"avx512vbmi"
(@_root_.List.cons
@_root_.String
"avx512vbmi2"
(@_root_.List.cons
@_root_.String
"avx512vl"
(@_root_.List.cons
@_root_.String
"avx512vnni"
(@_root_.List.cons
@_root_.String
"avx512vpopcntdq"
(@_root_.List.cons
@_root_.String
"bmi"
(@_root_.List.cons
@_root_.String
"bmi2"
(@_root_.List.cons
@_root_.String
"branchfusion"
(@_root_.List.cons
@_root_.String
"clflushopt"
(@_root_.List.cons
@_root_.String
"clwb"
(@_root_.List.cons
@_root_.String
"clzero"
(@_root_.List.cons
@_root_.String
"cmov"
(@_root_.List.cons
@_root_.String
"crc32"
(@_root_.List.cons
@_root_.String
"cx16"
(@_root_.List.cons
@_root_.String
"cx8"
(@_root_.List.cons
@_root_.String
"f16c"
(@_root_.List.cons
@_root_.String
"fast_15bytenop"
(@_root_.List.cons
@_root_.String
"fast_bextr"
(@_root_.List.cons
@_root_.String
"fast_dpwssd"
(@_root_.List.cons
@_root_.String
"fast_imm16"
(@_root_.List.cons
@_root_.String
"fast_lzcnt"
(@_root_.List.cons
@_root_.String
"fast_movbe"
(@_root_.List.cons
@_root_.String
"fast_scalar_fsqrt"
(@_root_.List.cons
@_root_.String
"fast_scalar_shift_masks"
(@_root_.List.cons
@_root_.String
"fast_variable_perlane_shuffle"
(@_root_.List.cons
@_root_.String
"fast_vector_fsqrt"
(@_root_.List.cons
@_root_.String
"fma"
(@_root_.List.cons
@_root_.String
"fsgsbase"
(@_root_.List.cons
@_root_.String
"fsrm"
(@_root_.List.cons
@_root_.String
"fxsr"
(@_root_.List.cons
@_root_.String
"gfni"
(@_root_.List.cons
@_root_.String
"idivq_to_divl"
(@_root_.List.cons
@_root_.String
"invpcid"
(@_root_.List.cons
@_root_.String
"lzcnt"
(@_root_.List.cons
@_root_.String
"macrofusion"
(@_root_.List.cons
@_root_.String
"mmx"
(@_root_.List.cons
@_root_.String
"movbe"
(@_root_.List.cons
@_root_.String
"mwaitx"
(@_root_.List.cons
@_root_.String
"nopl"
(@_root_.List.cons
@_root_.String
"pclmul"
(@_root_.List.cons
@_root_.String
"pku"
(@_root_.List.cons
@_root_.String
"popcnt"
(@_root_.List.cons
@_root_.String
"prfchw"
(@_root_.List.cons
@_root_.String
"rdpid"
(@_root_.List.cons
@_root_.String
"rdpru"
(@_root_.List.cons
@_root_.String
"rdrnd"
(@_root_.List.cons
@_root_.String
"rdseed"
(@_root_.List.cons
@_root_.String
"sahf"
(@_root_.List.cons
@_root_.String
"sbb_dep_breaking"
(@_root_.List.cons
@_root_.String
"sha"
(@_root_.List.cons
@_root_.String
"shstk"
(@_root_.List.cons
@_root_.String
"smap"
(@_root_.List.cons
@_root_.String
"smep"
(@_root_.List.cons
@_root_.String
"sse"
(@_root_.List.cons
@_root_.String
"sse2"
(@_root_.List.cons
@_root_.String
"sse3"
(@_root_.List.cons
@_root_.String
"sse4_1"
(@_root_.List.cons
@_root_.String
"sse4_2"
(@_root_.List.cons
@_root_.String
"sse4a"
(@_root_.List.cons
@_root_.String
"ssse3"
(@_root_.List.cons
@_root_.String
"vaes"
(@_root_.List.cons
@_root_.String
"vpclmulqdq"
(@_root_.List.cons
@_root_.String
"vzeroupper"
(@_root_.List.cons
@_root_.String
"wbnoinvd"
(@_root_.List.cons
@_root_.String
"x87"
(@_root_.List.cons
@_root_.String
"xsave"
(@_root_.List.cons
@_root_.String
"xsavec"
(@_root_.List.cons
@_root_.String
"xsaveopt"
(@_root_.List.cons
@_root_.String
"xsaves"
(@_root_.List.nil
@_root_.String))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
(@_root_.Option.some
@_root_.Bool
@_root_.Bool.false)
@_root_.Air2Lean.FloatSemantics.ieee)
"slices.prevItem"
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
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.ptrAdd
@_root_.Bool.false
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
(nat_lit 2)
(@_root_.instOfNat
(nat_lit 2))))))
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
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"q")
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.ptrAdd
@_root_.Bool.true
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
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
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.ptrElemVal
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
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
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Ty
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"many"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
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
@_root_.Air2Lean.Ty.void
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
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.noreturn
(@_root_.List.nil
@_root_.Air2Lean.Ty))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Layout
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.nil
@_root_.Air2Lean.Layout))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Global
(@_root_.List.nil
@_root_.Air2Lean.Global))
(@_root_.List.toArray
@_root_.Air2Lean.Identity.Record
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"slices.prevItem"
(@_root_.Option.some
@_root_.String
"root")
"slices.prevItem"
(@_root_.Option.none
@_root_.String))
(@_root_.List.nil
@_root_.Air2Lean.Identity.Record)))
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
"linux"
(@_root_.Option.some
@_root_.String
"[\"0.17.1\",\"x86_64-linux.5.10...7.2-gnu.2.31\",\"gnu\",\"znver4\",[\"64bit\",\"adx\",\"aes\",\"allow_light_256_bit\",\"avx\",\"avx2\",\"avx512bf16\",\"avx512bitalg\",\"avx512bw\",\"avx512cd\",\"avx512dq\",\"avx512f\",\"avx512ifma\",\"avx512vbmi\",\"avx512vbmi2\",\"avx512vl\",\"avx512vnni\",\"avx512vpopcntdq\",\"bmi\",\"bmi2\",\"branchfusion\",\"clflushopt\",\"clwb\",\"clzero\",\"cmov\",\"crc32\",\"cx16\",\"cx8\",\"f16c\",\"fast_15bytenop\",\"fast_bextr\",\"fast_dpwssd\",\"fast_imm16\",\"fast_lzcnt\",\"fast_movbe\",\"fast_scalar_fsqrt\",\"fast_scalar_shift_masks\",\"fast_variable_perlane_shuffle\",\"fast_vector_fsqrt\",\"fma\",\"fsgsbase\",\"fsrm\",\"fxsr\",\"gfni\",\"idivq_to_divl\",\"invpcid\",\"lzcnt\",\"macrofusion\",\"mmx\",\"movbe\",\"mwaitx\",\"nopl\",\"pclmul\",\"pku\",\"popcnt\",\"prfchw\",\"rdpid\",\"rdpru\",\"rdrnd\",\"rdseed\",\"sahf\",\"sbb_dep_breaking\",\"sha\",\"shstk\",\"smap\",\"smep\",\"sse\",\"sse2\",\"sse3\",\"sse4_1\",\"sse4_2\",\"sse4a\",\"ssse3\",\"vaes\",\"vpclmulqdq\",\"vzeroupper\",\"wbnoinvd\",\"x87\",\"xsave\",\"xsavec\",\"xsaveopt\",\"xsaves\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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
(@_root_.Air2Lean.NameBlocks.mk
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
"slices.Color"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat))))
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
"Empty"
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
"TooLong"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))))))

noncomputable def source_14 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_17_1
"x86_64"
"linux"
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
"64bit"
(@_root_.List.cons
@_root_.String
"adx"
(@_root_.List.cons
@_root_.String
"aes"
(@_root_.List.cons
@_root_.String
"allow_light_256_bit"
(@_root_.List.cons
@_root_.String
"avx"
(@_root_.List.cons
@_root_.String
"avx2"
(@_root_.List.cons
@_root_.String
"avx512bf16"
(@_root_.List.cons
@_root_.String
"avx512bitalg"
(@_root_.List.cons
@_root_.String
"avx512bw"
(@_root_.List.cons
@_root_.String
"avx512cd"
(@_root_.List.cons
@_root_.String
"avx512dq"
(@_root_.List.cons
@_root_.String
"avx512f"
(@_root_.List.cons
@_root_.String
"avx512ifma"
(@_root_.List.cons
@_root_.String
"avx512vbmi"
(@_root_.List.cons
@_root_.String
"avx512vbmi2"
(@_root_.List.cons
@_root_.String
"avx512vl"
(@_root_.List.cons
@_root_.String
"avx512vnni"
(@_root_.List.cons
@_root_.String
"avx512vpopcntdq"
(@_root_.List.cons
@_root_.String
"bmi"
(@_root_.List.cons
@_root_.String
"bmi2"
(@_root_.List.cons
@_root_.String
"branchfusion"
(@_root_.List.cons
@_root_.String
"clflushopt"
(@_root_.List.cons
@_root_.String
"clwb"
(@_root_.List.cons
@_root_.String
"clzero"
(@_root_.List.cons
@_root_.String
"cmov"
(@_root_.List.cons
@_root_.String
"crc32"
(@_root_.List.cons
@_root_.String
"cx16"
(@_root_.List.cons
@_root_.String
"cx8"
(@_root_.List.cons
@_root_.String
"f16c"
(@_root_.List.cons
@_root_.String
"fast_15bytenop"
(@_root_.List.cons
@_root_.String
"fast_bextr"
(@_root_.List.cons
@_root_.String
"fast_dpwssd"
(@_root_.List.cons
@_root_.String
"fast_imm16"
(@_root_.List.cons
@_root_.String
"fast_lzcnt"
(@_root_.List.cons
@_root_.String
"fast_movbe"
(@_root_.List.cons
@_root_.String
"fast_scalar_fsqrt"
(@_root_.List.cons
@_root_.String
"fast_scalar_shift_masks"
(@_root_.List.cons
@_root_.String
"fast_variable_perlane_shuffle"
(@_root_.List.cons
@_root_.String
"fast_vector_fsqrt"
(@_root_.List.cons
@_root_.String
"fma"
(@_root_.List.cons
@_root_.String
"fsgsbase"
(@_root_.List.cons
@_root_.String
"fsrm"
(@_root_.List.cons
@_root_.String
"fxsr"
(@_root_.List.cons
@_root_.String
"gfni"
(@_root_.List.cons
@_root_.String
"idivq_to_divl"
(@_root_.List.cons
@_root_.String
"invpcid"
(@_root_.List.cons
@_root_.String
"lzcnt"
(@_root_.List.cons
@_root_.String
"macrofusion"
(@_root_.List.cons
@_root_.String
"mmx"
(@_root_.List.cons
@_root_.String
"movbe"
(@_root_.List.cons
@_root_.String
"mwaitx"
(@_root_.List.cons
@_root_.String
"nopl"
(@_root_.List.cons
@_root_.String
"pclmul"
(@_root_.List.cons
@_root_.String
"pku"
(@_root_.List.cons
@_root_.String
"popcnt"
(@_root_.List.cons
@_root_.String
"prfchw"
(@_root_.List.cons
@_root_.String
"rdpid"
(@_root_.List.cons
@_root_.String
"rdpru"
(@_root_.List.cons
@_root_.String
"rdrnd"
(@_root_.List.cons
@_root_.String
"rdseed"
(@_root_.List.cons
@_root_.String
"sahf"
(@_root_.List.cons
@_root_.String
"sbb_dep_breaking"
(@_root_.List.cons
@_root_.String
"sha"
(@_root_.List.cons
@_root_.String
"shstk"
(@_root_.List.cons
@_root_.String
"smap"
(@_root_.List.cons
@_root_.String
"smep"
(@_root_.List.cons
@_root_.String
"sse"
(@_root_.List.cons
@_root_.String
"sse2"
(@_root_.List.cons
@_root_.String
"sse3"
(@_root_.List.cons
@_root_.String
"sse4_1"
(@_root_.List.cons
@_root_.String
"sse4_2"
(@_root_.List.cons
@_root_.String
"sse4a"
(@_root_.List.cons
@_root_.String
"ssse3"
(@_root_.List.cons
@_root_.String
"vaes"
(@_root_.List.cons
@_root_.String
"vpclmulqdq"
(@_root_.List.cons
@_root_.String
"vzeroupper"
(@_root_.List.cons
@_root_.String
"wbnoinvd"
(@_root_.List.cons
@_root_.String
"x87"
(@_root_.List.cons
@_root_.String
"xsave"
(@_root_.List.cons
@_root_.String
"xsavec"
(@_root_.List.cons
@_root_.String
"xsaveopt"
(@_root_.List.cons
@_root_.String
"xsaves"
(@_root_.List.nil
@_root_.String))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
(@_root_.Option.some
@_root_.Bool
@_root_.Bool.false)
@_root_.Air2Lean.FloatSemantics.ieee)
"slices.reverse"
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.sliceLen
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.cmp
@_root_.Air2Lean.CmpOp.eq
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3))))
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.condBr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))
(@_root_.List.toArray
@_root_.Air2Lean.Inst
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
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.ret
@_root_.Air2Lean.Val.void))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))
(@_root_.List.toArray
@_root_.Air2Lean.Inst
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
@_root_.Air2Lean.Inst)))))))))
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
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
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
(nat_lit 77)
(@_root_.instOfNatNat
(nat_lit 77)))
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
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))))))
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
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
@_root_.Air2Lean.Op.alloc)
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.sliceLen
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.arith
@_root_.Air2Lean.ArithOp.sub
@_root_.Air2Lean.Mode.checked
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11))))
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
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10))))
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
"j")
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
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14)))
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
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.loop
(@_root_.List.toArray
@_root_.Air2Lean.Inst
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
(@_root_.Air2Lean.Op.block
(@_root_.List.toArray
@_root_.Air2Lean.Inst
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))))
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
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8))))))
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
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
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
(nat_lit 20)
(@_root_.instOfNatNat
(nat_lit 20)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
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
(nat_lit 21)
(@_root_.instOfNatNat
(nat_lit 21)))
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
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19))))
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
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.condBr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 21)
(@_root_.instOfNatNat
(nat_lit 21))))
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
(@_root_.Air2Lean.Op.block
(@_root_.List.toArray
@_root_.Air2Lean.Inst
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
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))))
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
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))))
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.sliceLen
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.cmp
@_root_.Air2Lean.CmpOp.lt
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 24)
(@_root_.instOfNatNat
(nat_lit 24))))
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
(nat_lit 28)
(@_root_.instOfNatNat
(nat_lit 28)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.condBr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 26)
(@_root_.instOfNatNat
(nat_lit 26))))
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
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 27)
(@_root_.instOfNatNat
(nat_lit 27)))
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
(nat_lit 30)
(@_root_.instOfNatNat
(nat_lit 30)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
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
(nat_lit 24)
(@_root_.instOfNatNat
(nat_lit 24))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 25)
(@_root_.instOfNatNat
(nat_lit 25))))
(@_root_.List.nil
@_root_.Air2Lean.Val))))))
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
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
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
(nat_lit 32)
(@_root_.instOfNatNat
(nat_lit 32)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12)))
(@_root_.Air2Lean.Op.sliceElemVal
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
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
(nat_lit 85)
(@_root_.instOfNatNat
(nat_lit 85)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"t")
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
(nat_lit 87)
(@_root_.instOfNatNat
(nat_lit 87)))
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
(@_root_.Air2Lean.Op.sliceLen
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
(nat_lit 35)
(@_root_.instOfNatNat
(nat_lit 35)))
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
(nat_lit 36)
(@_root_.instOfNatNat
(nat_lit 36)))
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
(nat_lit 37)
(@_root_.instOfNatNat
(nat_lit 37)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.condBr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 35)
(@_root_.instOfNatNat
(nat_lit 35))))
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
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 36)
(@_root_.instOfNatNat
(nat_lit 36)))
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
(nat_lit 39)
(@_root_.instOfNatNat
(nat_lit 39)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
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
(nat_lit 33)
(@_root_.instOfNatNat
(nat_lit 33))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 34)
(@_root_.instOfNatNat
(nat_lit 34))))
(@_root_.List.nil
@_root_.Air2Lean.Val))))))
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
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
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
(nat_lit 41)
(@_root_.instOfNatNat
(nat_lit 41)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
(@_root_.Air2Lean.Op.elemPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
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
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10))))))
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
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))))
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
(@_root_.Air2Lean.Op.sliceLen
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
(nat_lit 44)
(@_root_.instOfNatNat
(nat_lit 44)))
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
(nat_lit 42)
(@_root_.instOfNatNat
(nat_lit 42))))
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
(nat_lit 45)
(@_root_.instOfNatNat
(nat_lit 45)))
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
(nat_lit 46)
(@_root_.instOfNatNat
(nat_lit 46)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.condBr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 44)
(@_root_.instOfNatNat
(nat_lit 44))))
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
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 45)
(@_root_.instOfNatNat
(nat_lit 45)))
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
(nat_lit 48)
(@_root_.instOfNatNat
(nat_lit 48)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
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
(nat_lit 42)
(@_root_.instOfNatNat
(nat_lit 42))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 43)
(@_root_.instOfNatNat
(nat_lit 43))))
(@_root_.List.nil
@_root_.Air2Lean.Val))))))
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
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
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
(nat_lit 50)
(@_root_.instOfNatNat
(nat_lit 50)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12)))
(@_root_.Air2Lean.Op.sliceElemVal
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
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
(nat_lit 51)
(@_root_.instOfNatNat
(nat_lit 51)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 41)
(@_root_.instOfNatNat
(nat_lit 41))))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 50)
(@_root_.instOfNatNat
(nat_lit 50))))))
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
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))))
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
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
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))))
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.sliceLen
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
(nat_lit 54)
(@_root_.instOfNatNat
(nat_lit 54)))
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
(nat_lit 52)
(@_root_.instOfNatNat
(nat_lit 52))))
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
(nat_lit 55)
(@_root_.instOfNatNat
(nat_lit 55)))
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
(nat_lit 56)
(@_root_.instOfNatNat
(nat_lit 56)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.condBr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 54)
(@_root_.instOfNatNat
(nat_lit 54))))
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
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 55)
(@_root_.instOfNatNat
(nat_lit 55)))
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
(nat_lit 58)
(@_root_.instOfNatNat
(nat_lit 58)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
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
(nat_lit 52)
(@_root_.instOfNatNat
(nat_lit 52))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 53)
(@_root_.instOfNatNat
(nat_lit 53))))
(@_root_.List.nil
@_root_.Air2Lean.Val))))))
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
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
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
(nat_lit 60)
(@_root_.instOfNatNat
(nat_lit 60)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
(@_root_.Air2Lean.Op.elemPtr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 52)
(@_root_.instOfNatNat
(nat_lit 52))))))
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
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 60)
(@_root_.instOfNatNat
(nat_lit 60))))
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
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12)))))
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
(nat_lit 62)
(@_root_.instOfNatNat
(nat_lit 62)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 23)
(@_root_.instOfNatNat
(nat_lit 23)))
@_root_.Air2Lean.Val.void))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))))))))))))))))))))))))))))))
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
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))))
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
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))))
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.arith
@_root_.Air2Lean.ArithOp.add
@_root_.Air2Lean.Mode.checked
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 63)
(@_root_.instOfNatNat
(nat_lit 63))))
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
(nat_lit 65)
(@_root_.instOfNatNat
(nat_lit 65)))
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
(nat_lit 64)
(@_root_.instOfNatNat
(nat_lit 64))))))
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))))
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.arith
@_root_.Air2Lean.ArithOp.sub
@_root_.Air2Lean.Mode.checked
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 66)
(@_root_.instOfNatNat
(nat_lit 66))))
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
(nat_lit 68)
(@_root_.instOfNatNat
(nat_lit 68)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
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
(nat_lit 67)
(@_root_.instOfNatNat
(nat_lit 67))))))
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
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16)))
@_root_.Air2Lean.Val.void))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))))))))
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
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14)))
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
(nat_lit 71)
(@_root_.instOfNatNat
(nat_lit 71)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.repeat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15)))))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))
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
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.ret
@_root_.Air2Lean.Val.void))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Ty
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"slice"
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
@_root_.Bool.true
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
(nat_lit 64)
(@_root_.instOfNatNat
(nat_lit 64))))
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
@_root_.Air2Lean.Ty.noreturn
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
(@_root_.Air2Lean.Ty.other
"fn (usize, usize) noreturn")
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
(@_root_.List.nil
@_root_.Air2Lean.Ty)))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.nil
@_root_.Air2Lean.Layout)))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Global
(@_root_.List.nil
@_root_.Air2Lean.Global))
(@_root_.List.toArray
@_root_.Air2Lean.Identity.Record
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"slices.reverse"
(@_root_.Option.some
@_root_.String
"root")
"slices.reverse"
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
@_root_.Air2Lean.Identity.Record)))))))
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
"linux"
(@_root_.Option.some
@_root_.String
"[\"0.17.1\",\"x86_64-linux.5.10...7.2-gnu.2.31\",\"gnu\",\"znver4\",[\"64bit\",\"adx\",\"aes\",\"allow_light_256_bit\",\"avx\",\"avx2\",\"avx512bf16\",\"avx512bitalg\",\"avx512bw\",\"avx512cd\",\"avx512dq\",\"avx512f\",\"avx512ifma\",\"avx512vbmi\",\"avx512vbmi2\",\"avx512vl\",\"avx512vnni\",\"avx512vpopcntdq\",\"bmi\",\"bmi2\",\"branchfusion\",\"clflushopt\",\"clwb\",\"clzero\",\"cmov\",\"crc32\",\"cx16\",\"cx8\",\"f16c\",\"fast_15bytenop\",\"fast_bextr\",\"fast_dpwssd\",\"fast_imm16\",\"fast_lzcnt\",\"fast_movbe\",\"fast_scalar_fsqrt\",\"fast_scalar_shift_masks\",\"fast_variable_perlane_shuffle\",\"fast_vector_fsqrt\",\"fma\",\"fsgsbase\",\"fsrm\",\"fxsr\",\"gfni\",\"idivq_to_divl\",\"invpcid\",\"lzcnt\",\"macrofusion\",\"mmx\",\"movbe\",\"mwaitx\",\"nopl\",\"pclmul\",\"pku\",\"popcnt\",\"prfchw\",\"rdpid\",\"rdpru\",\"rdrnd\",\"rdseed\",\"sahf\",\"sbb_dep_breaking\",\"sha\",\"shstk\",\"smap\",\"smep\",\"sse\",\"sse2\",\"sse3\",\"sse4_1\",\"sse4_2\",\"sse4a\",\"ssse3\",\"vaes\",\"vpclmulqdq\",\"vzeroupper\",\"wbnoinvd\",\"x87\",\"xsave\",\"xsavec\",\"xsaveopt\",\"xsaves\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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
(@_root_.Air2Lean.NameBlocks.mk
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
"slices.Color"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat))))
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
"Empty"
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
"TooLong"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))))))

noncomputable def source_15 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_17_1
"x86_64"
"linux"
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
"64bit"
(@_root_.List.cons
@_root_.String
"adx"
(@_root_.List.cons
@_root_.String
"aes"
(@_root_.List.cons
@_root_.String
"allow_light_256_bit"
(@_root_.List.cons
@_root_.String
"avx"
(@_root_.List.cons
@_root_.String
"avx2"
(@_root_.List.cons
@_root_.String
"avx512bf16"
(@_root_.List.cons
@_root_.String
"avx512bitalg"
(@_root_.List.cons
@_root_.String
"avx512bw"
(@_root_.List.cons
@_root_.String
"avx512cd"
(@_root_.List.cons
@_root_.String
"avx512dq"
(@_root_.List.cons
@_root_.String
"avx512f"
(@_root_.List.cons
@_root_.String
"avx512ifma"
(@_root_.List.cons
@_root_.String
"avx512vbmi"
(@_root_.List.cons
@_root_.String
"avx512vbmi2"
(@_root_.List.cons
@_root_.String
"avx512vl"
(@_root_.List.cons
@_root_.String
"avx512vnni"
(@_root_.List.cons
@_root_.String
"avx512vpopcntdq"
(@_root_.List.cons
@_root_.String
"bmi"
(@_root_.List.cons
@_root_.String
"bmi2"
(@_root_.List.cons
@_root_.String
"branchfusion"
(@_root_.List.cons
@_root_.String
"clflushopt"
(@_root_.List.cons
@_root_.String
"clwb"
(@_root_.List.cons
@_root_.String
"clzero"
(@_root_.List.cons
@_root_.String
"cmov"
(@_root_.List.cons
@_root_.String
"crc32"
(@_root_.List.cons
@_root_.String
"cx16"
(@_root_.List.cons
@_root_.String
"cx8"
(@_root_.List.cons
@_root_.String
"f16c"
(@_root_.List.cons
@_root_.String
"fast_15bytenop"
(@_root_.List.cons
@_root_.String
"fast_bextr"
(@_root_.List.cons
@_root_.String
"fast_dpwssd"
(@_root_.List.cons
@_root_.String
"fast_imm16"
(@_root_.List.cons
@_root_.String
"fast_lzcnt"
(@_root_.List.cons
@_root_.String
"fast_movbe"
(@_root_.List.cons
@_root_.String
"fast_scalar_fsqrt"
(@_root_.List.cons
@_root_.String
"fast_scalar_shift_masks"
(@_root_.List.cons
@_root_.String
"fast_variable_perlane_shuffle"
(@_root_.List.cons
@_root_.String
"fast_vector_fsqrt"
(@_root_.List.cons
@_root_.String
"fma"
(@_root_.List.cons
@_root_.String
"fsgsbase"
(@_root_.List.cons
@_root_.String
"fsrm"
(@_root_.List.cons
@_root_.String
"fxsr"
(@_root_.List.cons
@_root_.String
"gfni"
(@_root_.List.cons
@_root_.String
"idivq_to_divl"
(@_root_.List.cons
@_root_.String
"invpcid"
(@_root_.List.cons
@_root_.String
"lzcnt"
(@_root_.List.cons
@_root_.String
"macrofusion"
(@_root_.List.cons
@_root_.String
"mmx"
(@_root_.List.cons
@_root_.String
"movbe"
(@_root_.List.cons
@_root_.String
"mwaitx"
(@_root_.List.cons
@_root_.String
"nopl"
(@_root_.List.cons
@_root_.String
"pclmul"
(@_root_.List.cons
@_root_.String
"pku"
(@_root_.List.cons
@_root_.String
"popcnt"
(@_root_.List.cons
@_root_.String
"prfchw"
(@_root_.List.cons
@_root_.String
"rdpid"
(@_root_.List.cons
@_root_.String
"rdpru"
(@_root_.List.cons
@_root_.String
"rdrnd"
(@_root_.List.cons
@_root_.String
"rdseed"
(@_root_.List.cons
@_root_.String
"sahf"
(@_root_.List.cons
@_root_.String
"sbb_dep_breaking"
(@_root_.List.cons
@_root_.String
"sha"
(@_root_.List.cons
@_root_.String
"shstk"
(@_root_.List.cons
@_root_.String
"smap"
(@_root_.List.cons
@_root_.String
"smep"
(@_root_.List.cons
@_root_.String
"sse"
(@_root_.List.cons
@_root_.String
"sse2"
(@_root_.List.cons
@_root_.String
"sse3"
(@_root_.List.cons
@_root_.String
"sse4_1"
(@_root_.List.cons
@_root_.String
"sse4_2"
(@_root_.List.cons
@_root_.String
"sse4a"
(@_root_.List.cons
@_root_.String
"ssse3"
(@_root_.List.cons
@_root_.String
"vaes"
(@_root_.List.cons
@_root_.String
"vpclmulqdq"
(@_root_.List.cons
@_root_.String
"vzeroupper"
(@_root_.List.cons
@_root_.String
"wbnoinvd"
(@_root_.List.cons
@_root_.String
"x87"
(@_root_.List.cons
@_root_.String
"xsave"
(@_root_.List.cons
@_root_.String
"xsavec"
(@_root_.List.cons
@_root_.String
"xsaveopt"
(@_root_.List.cons
@_root_.String
"xsaves"
(@_root_.List.nil
@_root_.String))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
(@_root_.Option.some
@_root_.Bool
@_root_.Bool.false)
@_root_.Air2Lean.FloatSemantics.ieee)
"slices.second"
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.ptrAdd
@_root_.Bool.false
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
(nat_lit 1)
(@_root_.instOfNat
(nat_lit 1))))))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.ptrElemVal
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Ty
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"many"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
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
@_root_.Air2Lean.Ty.void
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
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.noreturn
(@_root_.List.nil
@_root_.Air2Lean.Ty))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Layout
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.nil
@_root_.Air2Lean.Layout))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Global
(@_root_.List.nil
@_root_.Air2Lean.Global))
(@_root_.List.toArray
@_root_.Air2Lean.Identity.Record
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"slices.second"
(@_root_.Option.some
@_root_.String
"root")
"slices.second"
(@_root_.Option.none
@_root_.String))
(@_root_.List.nil
@_root_.Air2Lean.Identity.Record)))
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
"linux"
(@_root_.Option.some
@_root_.String
"[\"0.17.1\",\"x86_64-linux.5.10...7.2-gnu.2.31\",\"gnu\",\"znver4\",[\"64bit\",\"adx\",\"aes\",\"allow_light_256_bit\",\"avx\",\"avx2\",\"avx512bf16\",\"avx512bitalg\",\"avx512bw\",\"avx512cd\",\"avx512dq\",\"avx512f\",\"avx512ifma\",\"avx512vbmi\",\"avx512vbmi2\",\"avx512vl\",\"avx512vnni\",\"avx512vpopcntdq\",\"bmi\",\"bmi2\",\"branchfusion\",\"clflushopt\",\"clwb\",\"clzero\",\"cmov\",\"crc32\",\"cx16\",\"cx8\",\"f16c\",\"fast_15bytenop\",\"fast_bextr\",\"fast_dpwssd\",\"fast_imm16\",\"fast_lzcnt\",\"fast_movbe\",\"fast_scalar_fsqrt\",\"fast_scalar_shift_masks\",\"fast_variable_perlane_shuffle\",\"fast_vector_fsqrt\",\"fma\",\"fsgsbase\",\"fsrm\",\"fxsr\",\"gfni\",\"idivq_to_divl\",\"invpcid\",\"lzcnt\",\"macrofusion\",\"mmx\",\"movbe\",\"mwaitx\",\"nopl\",\"pclmul\",\"pku\",\"popcnt\",\"prfchw\",\"rdpid\",\"rdpru\",\"rdrnd\",\"rdseed\",\"sahf\",\"sbb_dep_breaking\",\"sha\",\"shstk\",\"smap\",\"smep\",\"sse\",\"sse2\",\"sse3\",\"sse4_1\",\"sse4_2\",\"sse4a\",\"ssse3\",\"vaes\",\"vpclmulqdq\",\"vzeroupper\",\"wbnoinvd\",\"x87\",\"xsave\",\"xsavec\",\"xsaveopt\",\"xsaves\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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
(@_root_.Air2Lean.NameBlocks.mk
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
"slices.Color"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat))))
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
"Empty"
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
"TooLong"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))))))

noncomputable def source_16 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_17_1
"x86_64"
"linux"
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
"64bit"
(@_root_.List.cons
@_root_.String
"adx"
(@_root_.List.cons
@_root_.String
"aes"
(@_root_.List.cons
@_root_.String
"allow_light_256_bit"
(@_root_.List.cons
@_root_.String
"avx"
(@_root_.List.cons
@_root_.String
"avx2"
(@_root_.List.cons
@_root_.String
"avx512bf16"
(@_root_.List.cons
@_root_.String
"avx512bitalg"
(@_root_.List.cons
@_root_.String
"avx512bw"
(@_root_.List.cons
@_root_.String
"avx512cd"
(@_root_.List.cons
@_root_.String
"avx512dq"
(@_root_.List.cons
@_root_.String
"avx512f"
(@_root_.List.cons
@_root_.String
"avx512ifma"
(@_root_.List.cons
@_root_.String
"avx512vbmi"
(@_root_.List.cons
@_root_.String
"avx512vbmi2"
(@_root_.List.cons
@_root_.String
"avx512vl"
(@_root_.List.cons
@_root_.String
"avx512vnni"
(@_root_.List.cons
@_root_.String
"avx512vpopcntdq"
(@_root_.List.cons
@_root_.String
"bmi"
(@_root_.List.cons
@_root_.String
"bmi2"
(@_root_.List.cons
@_root_.String
"branchfusion"
(@_root_.List.cons
@_root_.String
"clflushopt"
(@_root_.List.cons
@_root_.String
"clwb"
(@_root_.List.cons
@_root_.String
"clzero"
(@_root_.List.cons
@_root_.String
"cmov"
(@_root_.List.cons
@_root_.String
"crc32"
(@_root_.List.cons
@_root_.String
"cx16"
(@_root_.List.cons
@_root_.String
"cx8"
(@_root_.List.cons
@_root_.String
"f16c"
(@_root_.List.cons
@_root_.String
"fast_15bytenop"
(@_root_.List.cons
@_root_.String
"fast_bextr"
(@_root_.List.cons
@_root_.String
"fast_dpwssd"
(@_root_.List.cons
@_root_.String
"fast_imm16"
(@_root_.List.cons
@_root_.String
"fast_lzcnt"
(@_root_.List.cons
@_root_.String
"fast_movbe"
(@_root_.List.cons
@_root_.String
"fast_scalar_fsqrt"
(@_root_.List.cons
@_root_.String
"fast_scalar_shift_masks"
(@_root_.List.cons
@_root_.String
"fast_variable_perlane_shuffle"
(@_root_.List.cons
@_root_.String
"fast_vector_fsqrt"
(@_root_.List.cons
@_root_.String
"fma"
(@_root_.List.cons
@_root_.String
"fsgsbase"
(@_root_.List.cons
@_root_.String
"fsrm"
(@_root_.List.cons
@_root_.String
"fxsr"
(@_root_.List.cons
@_root_.String
"gfni"
(@_root_.List.cons
@_root_.String
"idivq_to_divl"
(@_root_.List.cons
@_root_.String
"invpcid"
(@_root_.List.cons
@_root_.String
"lzcnt"
(@_root_.List.cons
@_root_.String
"macrofusion"
(@_root_.List.cons
@_root_.String
"mmx"
(@_root_.List.cons
@_root_.String
"movbe"
(@_root_.List.cons
@_root_.String
"mwaitx"
(@_root_.List.cons
@_root_.String
"nopl"
(@_root_.List.cons
@_root_.String
"pclmul"
(@_root_.List.cons
@_root_.String
"pku"
(@_root_.List.cons
@_root_.String
"popcnt"
(@_root_.List.cons
@_root_.String
"prfchw"
(@_root_.List.cons
@_root_.String
"rdpid"
(@_root_.List.cons
@_root_.String
"rdpru"
(@_root_.List.cons
@_root_.String
"rdrnd"
(@_root_.List.cons
@_root_.String
"rdseed"
(@_root_.List.cons
@_root_.String
"sahf"
(@_root_.List.cons
@_root_.String
"sbb_dep_breaking"
(@_root_.List.cons
@_root_.String
"sha"
(@_root_.List.cons
@_root_.String
"shstk"
(@_root_.List.cons
@_root_.String
"smap"
(@_root_.List.cons
@_root_.String
"smep"
(@_root_.List.cons
@_root_.String
"sse"
(@_root_.List.cons
@_root_.String
"sse2"
(@_root_.List.cons
@_root_.String
"sse3"
(@_root_.List.cons
@_root_.String
"sse4_1"
(@_root_.List.cons
@_root_.String
"sse4_2"
(@_root_.List.cons
@_root_.String
"sse4a"
(@_root_.List.cons
@_root_.String
"ssse3"
(@_root_.List.cons
@_root_.String
"vaes"
(@_root_.List.cons
@_root_.String
"vpclmulqdq"
(@_root_.List.cons
@_root_.String
"vzeroupper"
(@_root_.List.cons
@_root_.String
"wbnoinvd"
(@_root_.List.cons
@_root_.String
"x87"
(@_root_.List.cons
@_root_.String
"xsave"
(@_root_.List.cons
@_root_.String
"xsavec"
(@_root_.List.cons
@_root_.String
"xsaveopt"
(@_root_.List.cons
@_root_.String
"xsaves"
(@_root_.List.nil
@_root_.String))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
(@_root_.Option.some
@_root_.Bool
@_root_.Bool.false)
@_root_.Air2Lean.FloatSemantics.ieee)
"slices.sentinelArr"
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
(nat_lit 32)
(@_root_.instOfNatNat
(nat_lit 32)))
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.elemPtr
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
(nat_lit 33)
(@_root_.instOfNatNat
(nat_lit 33)))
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.trunc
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
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.elemPtr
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
(nat_lit 1)
(@_root_.instOfNat
(nat_lit 1))))))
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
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
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.elemPtr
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
(nat_lit 2)
(@_root_.instOfNat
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
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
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
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.elemPtr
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
(nat_lit 3)
(@_root_.instOfNat
(nat_lit 3))))))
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
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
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
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 7)
(@_root_.instOfNat
(nat_lit 7))))))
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
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"x")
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
(nat_lit 35)
(@_root_.instOfNatNat
(nat_lit 35)))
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
(nat_lit 36)
(@_root_.instOfNatNat
(nat_lit 36)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"p")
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
(nat_lit 37)
(@_root_.instOfNatNat
(nat_lit 37)))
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))))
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
@_root_.Air2Lean.Op.alloc)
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14))))))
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
(@_root_.Air2Lean.Op.bitcast
@_root_.Bool.false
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
(nat_lit 38)
(@_root_.instOfNatNat
(nat_lit 38)))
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
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14)))))))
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))))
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
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"lit")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.agg
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 120)
(@_root_.instOfNat
(nat_lit 120))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 121)
(@_root_.instOfNat
(nat_lit 121))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 122)
(@_root_.instOfNat
(nat_lit 122))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 0)
(@_root_.instOfNat
(nat_lit 0))))
(@_root_.List.nil
@_root_.Air2Lean.Val))))))))))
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
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.Air2Lean.Op.cmp
@_root_.Air2Lean.CmpOp.le
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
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
(nat_lit 21)
(@_root_.instOfNatNat
(nat_lit 21)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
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
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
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
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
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
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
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
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.ptrElemVal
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
(nat_lit 43)
(@_root_.instOfNatNat
(nat_lit 43)))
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.arrayElemVal
(@_root_.Air2Lean.Val.agg
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 120)
(@_root_.instOfNat
(nat_lit 120))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 121)
(@_root_.instOfNat
(nat_lit 121))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 122)
(@_root_.instOfNat
(nat_lit 122))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 0)
(@_root_.instOfNat
(nat_lit 0))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))))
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
(nat_lit 27)
(@_root_.instOfNatNat
(nat_lit 27)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.arith
@_root_.Air2Lean.ArithOp.add
@_root_.Air2Lean.Mode.wrap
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
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))))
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
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13)))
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
(nat_lit 29)
(@_root_.instOfNatNat
(nat_lit 29)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.load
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.arith
@_root_.Air2Lean.ArithOp.add
@_root_.Air2Lean.Mode.wrap
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 27)
(@_root_.instOfNatNat
(nat_lit 27))))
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
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))))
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
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 30)
(@_root_.instOfNatNat
(nat_lit 30))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))))))))))))))))))))))))))))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Ty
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
(@_root_.Air2Lean.Ty.int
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.struct
"slices.Tag"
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
"name"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8))))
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat))))))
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
(@_root_.Air2Lean.Ty.array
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
@_root_.Bool.true)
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
@_root_.Air2Lean.Ty.bool
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.noreturn
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn (usize, usize) noreturn")
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
(@_root_.List.nil
@_root_.Air2Lean.Ty))))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Layout
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
(@_root_.Air2Lean.Layout.mk
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5))))
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
(@_root_.List.toArray
@_root_.Nat
(@_root_.List.nil
@_root_.Nat))
(@_root_.Option.none
@_root_.Nat)
@_root_.Bool.true
(@_root_.Option.none
@_root_.Nat)
(@_root_.Option.some
@_root_.Air2Lean.SentinelItem
(@_root_.Air2Lean.SentinelItem.int
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 0)
(@_root_.instOfNat
(nat_lit 0)))))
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
"slices.sentinelArr"
(@_root_.Option.some
@_root_.String
"root")
"slices.sentinelArr"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"slices.Tag"
(@_root_.Option.some
@_root_.String
"root")
"slices.Tag"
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
"linux"
(@_root_.Option.some
@_root_.String
"[\"0.17.1\",\"x86_64-linux.5.10...7.2-gnu.2.31\",\"gnu\",\"znver4\",[\"64bit\",\"adx\",\"aes\",\"allow_light_256_bit\",\"avx\",\"avx2\",\"avx512bf16\",\"avx512bitalg\",\"avx512bw\",\"avx512cd\",\"avx512dq\",\"avx512f\",\"avx512ifma\",\"avx512vbmi\",\"avx512vbmi2\",\"avx512vl\",\"avx512vnni\",\"avx512vpopcntdq\",\"bmi\",\"bmi2\",\"branchfusion\",\"clflushopt\",\"clwb\",\"clzero\",\"cmov\",\"crc32\",\"cx16\",\"cx8\",\"f16c\",\"fast_15bytenop\",\"fast_bextr\",\"fast_dpwssd\",\"fast_imm16\",\"fast_lzcnt\",\"fast_movbe\",\"fast_scalar_fsqrt\",\"fast_scalar_shift_masks\",\"fast_variable_perlane_shuffle\",\"fast_vector_fsqrt\",\"fma\",\"fsgsbase\",\"fsrm\",\"fxsr\",\"gfni\",\"idivq_to_divl\",\"invpcid\",\"lzcnt\",\"macrofusion\",\"mmx\",\"movbe\",\"mwaitx\",\"nopl\",\"pclmul\",\"pku\",\"popcnt\",\"prfchw\",\"rdpid\",\"rdpru\",\"rdrnd\",\"rdseed\",\"sahf\",\"sbb_dep_breaking\",\"sha\",\"shstk\",\"smap\",\"smep\",\"sse\",\"sse2\",\"sse3\",\"sse4_1\",\"sse4_2\",\"sse4a\",\"ssse3\",\"vaes\",\"vpclmulqdq\",\"vzeroupper\",\"wbnoinvd\",\"x87\",\"xsave\",\"xsavec\",\"xsaveopt\",\"xsaves\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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
(@_root_.Air2Lean.NameBlocks.mk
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
"slices.Color"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat))))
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
"Empty"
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
"TooLong"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))))))

noncomputable def source_17 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_17_1
"x86_64"
"linux"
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
"64bit"
(@_root_.List.cons
@_root_.String
"adx"
(@_root_.List.cons
@_root_.String
"aes"
(@_root_.List.cons
@_root_.String
"allow_light_256_bit"
(@_root_.List.cons
@_root_.String
"avx"
(@_root_.List.cons
@_root_.String
"avx2"
(@_root_.List.cons
@_root_.String
"avx512bf16"
(@_root_.List.cons
@_root_.String
"avx512bitalg"
(@_root_.List.cons
@_root_.String
"avx512bw"
(@_root_.List.cons
@_root_.String
"avx512cd"
(@_root_.List.cons
@_root_.String
"avx512dq"
(@_root_.List.cons
@_root_.String
"avx512f"
(@_root_.List.cons
@_root_.String
"avx512ifma"
(@_root_.List.cons
@_root_.String
"avx512vbmi"
(@_root_.List.cons
@_root_.String
"avx512vbmi2"
(@_root_.List.cons
@_root_.String
"avx512vl"
(@_root_.List.cons
@_root_.String
"avx512vnni"
(@_root_.List.cons
@_root_.String
"avx512vpopcntdq"
(@_root_.List.cons
@_root_.String
"bmi"
(@_root_.List.cons
@_root_.String
"bmi2"
(@_root_.List.cons
@_root_.String
"branchfusion"
(@_root_.List.cons
@_root_.String
"clflushopt"
(@_root_.List.cons
@_root_.String
"clwb"
(@_root_.List.cons
@_root_.String
"clzero"
(@_root_.List.cons
@_root_.String
"cmov"
(@_root_.List.cons
@_root_.String
"crc32"
(@_root_.List.cons
@_root_.String
"cx16"
(@_root_.List.cons
@_root_.String
"cx8"
(@_root_.List.cons
@_root_.String
"f16c"
(@_root_.List.cons
@_root_.String
"fast_15bytenop"
(@_root_.List.cons
@_root_.String
"fast_bextr"
(@_root_.List.cons
@_root_.String
"fast_dpwssd"
(@_root_.List.cons
@_root_.String
"fast_imm16"
(@_root_.List.cons
@_root_.String
"fast_lzcnt"
(@_root_.List.cons
@_root_.String
"fast_movbe"
(@_root_.List.cons
@_root_.String
"fast_scalar_fsqrt"
(@_root_.List.cons
@_root_.String
"fast_scalar_shift_masks"
(@_root_.List.cons
@_root_.String
"fast_variable_perlane_shuffle"
(@_root_.List.cons
@_root_.String
"fast_vector_fsqrt"
(@_root_.List.cons
@_root_.String
"fma"
(@_root_.List.cons
@_root_.String
"fsgsbase"
(@_root_.List.cons
@_root_.String
"fsrm"
(@_root_.List.cons
@_root_.String
"fxsr"
(@_root_.List.cons
@_root_.String
"gfni"
(@_root_.List.cons
@_root_.String
"idivq_to_divl"
(@_root_.List.cons
@_root_.String
"invpcid"
(@_root_.List.cons
@_root_.String
"lzcnt"
(@_root_.List.cons
@_root_.String
"macrofusion"
(@_root_.List.cons
@_root_.String
"mmx"
(@_root_.List.cons
@_root_.String
"movbe"
(@_root_.List.cons
@_root_.String
"mwaitx"
(@_root_.List.cons
@_root_.String
"nopl"
(@_root_.List.cons
@_root_.String
"pclmul"
(@_root_.List.cons
@_root_.String
"pku"
(@_root_.List.cons
@_root_.String
"popcnt"
(@_root_.List.cons
@_root_.String
"prfchw"
(@_root_.List.cons
@_root_.String
"rdpid"
(@_root_.List.cons
@_root_.String
"rdpru"
(@_root_.List.cons
@_root_.String
"rdrnd"
(@_root_.List.cons
@_root_.String
"rdseed"
(@_root_.List.cons
@_root_.String
"sahf"
(@_root_.List.cons
@_root_.String
"sbb_dep_breaking"
(@_root_.List.cons
@_root_.String
"sha"
(@_root_.List.cons
@_root_.String
"shstk"
(@_root_.List.cons
@_root_.String
"smap"
(@_root_.List.cons
@_root_.String
"smep"
(@_root_.List.cons
@_root_.String
"sse"
(@_root_.List.cons
@_root_.String
"sse2"
(@_root_.List.cons
@_root_.String
"sse3"
(@_root_.List.cons
@_root_.String
"sse4_1"
(@_root_.List.cons
@_root_.String
"sse4_2"
(@_root_.List.cons
@_root_.String
"sse4a"
(@_root_.List.cons
@_root_.String
"ssse3"
(@_root_.List.cons
@_root_.String
"vaes"
(@_root_.List.cons
@_root_.String
"vpclmulqdq"
(@_root_.List.cons
@_root_.String
"vzeroupper"
(@_root_.List.cons
@_root_.String
"wbnoinvd"
(@_root_.List.cons
@_root_.String
"x87"
(@_root_.List.cons
@_root_.String
"xsave"
(@_root_.List.cons
@_root_.String
"xsavec"
(@_root_.List.cons
@_root_.String
"xsaveopt"
(@_root_.List.cons
@_root_.String
"xsaves"
(@_root_.List.nil
@_root_.String))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
(@_root_.Option.some
@_root_.Bool
@_root_.Bool.false)
@_root_.Air2Lean.FloatSemantics.ieee)
"slices.subZ"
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.List.cons
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.List.nil
@_root_.Nat)))))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.arg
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
(nat_lit 29)
(@_root_.instOfNatNat
(nat_lit 29)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
(@_root_.Air2Lean.Op.slicePtr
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.Air2Lean.Op.ptrAdd
@_root_.Bool.false
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3))))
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.cmp
@_root_.Air2Lean.CmpOp.le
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
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.Air2Lean.Op.block
(@_root_.List.toArray
@_root_.Air2Lean.Inst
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
(@_root_.Air2Lean.Op.condBr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5))))
(@_root_.List.toArray
@_root_.Air2Lean.Inst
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
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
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
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"debug.FullPanic((function 'defaultPanic')).startGreaterThanEnd"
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
(@_root_.List.nil
@_root_.Air2Lean.Val))))))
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
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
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
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.arith
@_root_.Air2Lean.ArithOp.sub
@_root_.Air2Lean.Mode.unchecked
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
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
(@_root_.Air2Lean.Op.sliceLen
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.arith
@_root_.Air2Lean.ArithOp.add
@_root_.Air2Lean.Mode.checked
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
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
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.cmp
@_root_.Air2Lean.CmpOp.le
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13))))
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
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.Air2Lean.Op.block
(@_root_.List.toArray
@_root_.Air2Lean.Inst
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
(@_root_.Air2Lean.Op.condBr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14))))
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
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15)))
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
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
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
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12))))
(@_root_.List.nil
@_root_.Air2Lean.Val))))))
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
(nat_lit 20)
(@_root_.instOfNatNat
(nat_lit 20)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.slice
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))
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
(nat_lit 21)
(@_root_.instOfNatNat
(nat_lit 21)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.Air2Lean.Op.sliceElemVal
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 20)
(@_root_.instOfNatNat
(nat_lit 20))))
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
(nat_lit 22)
(@_root_.instOfNatNat
(nat_lit 22)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.cmp
@_root_.Air2Lean.CmpOp.eq
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 0)
(@_root_.instOfNat
(nat_lit 0))))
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
(nat_lit 23)
(@_root_.instOfNatNat
(nat_lit 23)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.condBr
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
(nat_lit 25)
(@_root_.instOfNatNat
(nat_lit 25)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 23)
(@_root_.instOfNatNat
(nat_lit 23)))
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
(nat_lit 26)
(@_root_.instOfNatNat
(nat_lit 26)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"debug.FullPanic((function 'defaultPanic')).sentinelMismatch__anon_1459dd027f9d"
@_root_.Bool.true
(@_root_.Option.none
@_root_.String))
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
(nat_lit 0)
(@_root_.instOfNat
(nat_lit 0))))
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
(nat_lit 27)
(@_root_.instOfNatNat
(nat_lit 27)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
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
(nat_lit 30)
(@_root_.instOfNatNat
(nat_lit 30)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
(nat_lit 28)
(@_root_.instOfNatNat
(nat_lit 28)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 20)
(@_root_.instOfNatNat
(nat_lit 20))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Ty
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"slice"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10))))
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
"slice"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10))))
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
@_root_.Air2Lean.Ty.void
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
"many"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.bool
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.noreturn
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn (usize, usize) noreturn")
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.int
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn (u8, u8) noreturn")
(@_root_.List.nil
@_root_.Air2Lean.Ty))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
@_root_.Bool.true
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.nil
@_root_.Air2Lean.Layout))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Global
(@_root_.List.nil
@_root_.Air2Lean.Global))
(@_root_.List.toArray
@_root_.Air2Lean.Identity.Record
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"slices.subZ"
(@_root_.Option.some
@_root_.String
"root")
"slices.subZ"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"debug.FullPanic((function 'defaultPanic')).startGreaterThanEnd"
(@_root_.Option.some
@_root_.String
"std")
"debug.FullPanic((function 'defaultPanic')).startGreaterThanEnd"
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
"debug.FullPanic((function 'defaultPanic')).sentinelMismatch__anon_1459dd027f9d"
(@_root_.Option.some
@_root_.String
"std")
"debug.FullPanic((function 'defaultPanic')).sentinelMismatch__anon_1459dd027f9d"
(@_root_.Option.some
@_root_.String
"1459dd027f9da3b39ee94bd2218d5a090eaba2b99f58f03696bdd91af2d96a1e"))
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
"linux"
(@_root_.Option.some
@_root_.String
"[\"0.17.1\",\"x86_64-linux.5.10...7.2-gnu.2.31\",\"gnu\",\"znver4\",[\"64bit\",\"adx\",\"aes\",\"allow_light_256_bit\",\"avx\",\"avx2\",\"avx512bf16\",\"avx512bitalg\",\"avx512bw\",\"avx512cd\",\"avx512dq\",\"avx512f\",\"avx512ifma\",\"avx512vbmi\",\"avx512vbmi2\",\"avx512vl\",\"avx512vnni\",\"avx512vpopcntdq\",\"bmi\",\"bmi2\",\"branchfusion\",\"clflushopt\",\"clwb\",\"clzero\",\"cmov\",\"crc32\",\"cx16\",\"cx8\",\"f16c\",\"fast_15bytenop\",\"fast_bextr\",\"fast_dpwssd\",\"fast_imm16\",\"fast_lzcnt\",\"fast_movbe\",\"fast_scalar_fsqrt\",\"fast_scalar_shift_masks\",\"fast_variable_perlane_shuffle\",\"fast_vector_fsqrt\",\"fma\",\"fsgsbase\",\"fsrm\",\"fxsr\",\"gfni\",\"idivq_to_divl\",\"invpcid\",\"lzcnt\",\"macrofusion\",\"mmx\",\"movbe\",\"mwaitx\",\"nopl\",\"pclmul\",\"pku\",\"popcnt\",\"prfchw\",\"rdpid\",\"rdpru\",\"rdrnd\",\"rdseed\",\"sahf\",\"sbb_dep_breaking\",\"sha\",\"shstk\",\"smap\",\"smep\",\"sse\",\"sse2\",\"sse3\",\"sse4_1\",\"sse4_2\",\"sse4a\",\"ssse3\",\"vaes\",\"vpclmulqdq\",\"vzeroupper\",\"wbnoinvd\",\"x87\",\"xsave\",\"xsavec\",\"xsaveopt\",\"xsaves\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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
(@_root_.Air2Lean.NameBlocks.mk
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
"slices.Color"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat))))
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
"Empty"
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
"TooLong"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))))))

noncomputable def source_18 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_17_1
"x86_64"
"linux"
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
"64bit"
(@_root_.List.cons
@_root_.String
"adx"
(@_root_.List.cons
@_root_.String
"aes"
(@_root_.List.cons
@_root_.String
"allow_light_256_bit"
(@_root_.List.cons
@_root_.String
"avx"
(@_root_.List.cons
@_root_.String
"avx2"
(@_root_.List.cons
@_root_.String
"avx512bf16"
(@_root_.List.cons
@_root_.String
"avx512bitalg"
(@_root_.List.cons
@_root_.String
"avx512bw"
(@_root_.List.cons
@_root_.String
"avx512cd"
(@_root_.List.cons
@_root_.String
"avx512dq"
(@_root_.List.cons
@_root_.String
"avx512f"
(@_root_.List.cons
@_root_.String
"avx512ifma"
(@_root_.List.cons
@_root_.String
"avx512vbmi"
(@_root_.List.cons
@_root_.String
"avx512vbmi2"
(@_root_.List.cons
@_root_.String
"avx512vl"
(@_root_.List.cons
@_root_.String
"avx512vnni"
(@_root_.List.cons
@_root_.String
"avx512vpopcntdq"
(@_root_.List.cons
@_root_.String
"bmi"
(@_root_.List.cons
@_root_.String
"bmi2"
(@_root_.List.cons
@_root_.String
"branchfusion"
(@_root_.List.cons
@_root_.String
"clflushopt"
(@_root_.List.cons
@_root_.String
"clwb"
(@_root_.List.cons
@_root_.String
"clzero"
(@_root_.List.cons
@_root_.String
"cmov"
(@_root_.List.cons
@_root_.String
"crc32"
(@_root_.List.cons
@_root_.String
"cx16"
(@_root_.List.cons
@_root_.String
"cx8"
(@_root_.List.cons
@_root_.String
"f16c"
(@_root_.List.cons
@_root_.String
"fast_15bytenop"
(@_root_.List.cons
@_root_.String
"fast_bextr"
(@_root_.List.cons
@_root_.String
"fast_dpwssd"
(@_root_.List.cons
@_root_.String
"fast_imm16"
(@_root_.List.cons
@_root_.String
"fast_lzcnt"
(@_root_.List.cons
@_root_.String
"fast_movbe"
(@_root_.List.cons
@_root_.String
"fast_scalar_fsqrt"
(@_root_.List.cons
@_root_.String
"fast_scalar_shift_masks"
(@_root_.List.cons
@_root_.String
"fast_variable_perlane_shuffle"
(@_root_.List.cons
@_root_.String
"fast_vector_fsqrt"
(@_root_.List.cons
@_root_.String
"fma"
(@_root_.List.cons
@_root_.String
"fsgsbase"
(@_root_.List.cons
@_root_.String
"fsrm"
(@_root_.List.cons
@_root_.String
"fxsr"
(@_root_.List.cons
@_root_.String
"gfni"
(@_root_.List.cons
@_root_.String
"idivq_to_divl"
(@_root_.List.cons
@_root_.String
"invpcid"
(@_root_.List.cons
@_root_.String
"lzcnt"
(@_root_.List.cons
@_root_.String
"macrofusion"
(@_root_.List.cons
@_root_.String
"mmx"
(@_root_.List.cons
@_root_.String
"movbe"
(@_root_.List.cons
@_root_.String
"mwaitx"
(@_root_.List.cons
@_root_.String
"nopl"
(@_root_.List.cons
@_root_.String
"pclmul"
(@_root_.List.cons
@_root_.String
"pku"
(@_root_.List.cons
@_root_.String
"popcnt"
(@_root_.List.cons
@_root_.String
"prfchw"
(@_root_.List.cons
@_root_.String
"rdpid"
(@_root_.List.cons
@_root_.String
"rdpru"
(@_root_.List.cons
@_root_.String
"rdrnd"
(@_root_.List.cons
@_root_.String
"rdseed"
(@_root_.List.cons
@_root_.String
"sahf"
(@_root_.List.cons
@_root_.String
"sbb_dep_breaking"
(@_root_.List.cons
@_root_.String
"sha"
(@_root_.List.cons
@_root_.String
"shstk"
(@_root_.List.cons
@_root_.String
"smap"
(@_root_.List.cons
@_root_.String
"smep"
(@_root_.List.cons
@_root_.String
"sse"
(@_root_.List.cons
@_root_.String
"sse2"
(@_root_.List.cons
@_root_.String
"sse3"
(@_root_.List.cons
@_root_.String
"sse4_1"
(@_root_.List.cons
@_root_.String
"sse4_2"
(@_root_.List.cons
@_root_.String
"sse4a"
(@_root_.List.cons
@_root_.String
"ssse3"
(@_root_.List.cons
@_root_.String
"vaes"
(@_root_.List.cons
@_root_.String
"vpclmulqdq"
(@_root_.List.cons
@_root_.String
"vzeroupper"
(@_root_.List.cons
@_root_.String
"wbnoinvd"
(@_root_.List.cons
@_root_.String
"x87"
(@_root_.List.cons
@_root_.String
"xsave"
(@_root_.List.cons
@_root_.String
"xsavec"
(@_root_.List.cons
@_root_.String
"xsaveopt"
(@_root_.List.cons
@_root_.String
"xsaves"
(@_root_.List.nil
@_root_.String))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
(@_root_.Option.some
@_root_.Bool
@_root_.Bool.false)
@_root_.Air2Lean.FloatSemantics.ieee)
"slices.sumMid"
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
(nat_lit 23)
(@_root_.instOfNatNat
(nat_lit 23)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.Air2Lean.Op.sliceLen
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
(nat_lit 24)
(@_root_.instOfNatNat
(nat_lit 24)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.Air2Lean.Op.arith
@_root_.Air2Lean.ArithOp.sub
@_root_.Air2Lean.Mode.checked
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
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
(nat_lit 25)
(@_root_.instOfNatNat
(nat_lit 25)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.slicePtr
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.ptrAdd
@_root_.Bool.false
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3))))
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.cmp
@_root_.Air2Lean.CmpOp.le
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
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.Air2Lean.Op.condBr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5))))
(@_root_.List.toArray
@_root_.Air2Lean.Inst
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
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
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
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"debug.FullPanic((function 'defaultPanic')).startGreaterThanEnd"
@_root_.Bool.true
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
(nat_lit 1)
(@_root_.instOfNat
(nat_lit 1))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
(@_root_.List.nil
@_root_.Air2Lean.Val))))))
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
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.Air2Lean.Op.arith
@_root_.Air2Lean.ArithOp.sub
@_root_.Air2Lean.Mode.unchecked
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
(nat_lit 1)
(@_root_.instOfNat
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
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.Air2Lean.Op.sliceLen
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
(@_root_.Air2Lean.Op.cmp
@_root_.Air2Lean.CmpOp.le
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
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
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14)))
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
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14)))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12))))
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
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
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
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.slice
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))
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
(nat_lit 20)
(@_root_.instOfNatNat
(nat_lit 20)))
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
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19))))))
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(nat_lit 21)
(@_root_.instOfNatNat
(nat_lit 21)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"slices.sumSlice"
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
(nat_lit 27)
(@_root_.instOfNatNat
(nat_lit 27)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 21)
(@_root_.instOfNatNat
(nat_lit 21))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))))))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Ty
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"slice"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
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
@_root_.Bool.true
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
"many"
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.bool
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.noreturn
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn (usize, usize) noreturn")
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"slice"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn ([]const u32) u32")
(@_root_.List.nil
@_root_.Air2Lean.Ty)))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.nil
@_root_.Air2Lean.Layout)))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Global
(@_root_.List.nil
@_root_.Air2Lean.Global))
(@_root_.List.toArray
@_root_.Air2Lean.Identity.Record
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"slices.sumMid"
(@_root_.Option.some
@_root_.String
"root")
"slices.sumMid"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"debug.FullPanic((function 'defaultPanic')).startGreaterThanEnd"
(@_root_.Option.some
@_root_.String
"std")
"debug.FullPanic((function 'defaultPanic')).startGreaterThanEnd"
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
"slices.sumSlice"
(@_root_.Option.some
@_root_.String
"root")
"slices.sumSlice"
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
"linux"
(@_root_.Option.some
@_root_.String
"[\"0.17.1\",\"x86_64-linux.5.10...7.2-gnu.2.31\",\"gnu\",\"znver4\",[\"64bit\",\"adx\",\"aes\",\"allow_light_256_bit\",\"avx\",\"avx2\",\"avx512bf16\",\"avx512bitalg\",\"avx512bw\",\"avx512cd\",\"avx512dq\",\"avx512f\",\"avx512ifma\",\"avx512vbmi\",\"avx512vbmi2\",\"avx512vl\",\"avx512vnni\",\"avx512vpopcntdq\",\"bmi\",\"bmi2\",\"branchfusion\",\"clflushopt\",\"clwb\",\"clzero\",\"cmov\",\"crc32\",\"cx16\",\"cx8\",\"f16c\",\"fast_15bytenop\",\"fast_bextr\",\"fast_dpwssd\",\"fast_imm16\",\"fast_lzcnt\",\"fast_movbe\",\"fast_scalar_fsqrt\",\"fast_scalar_shift_masks\",\"fast_variable_perlane_shuffle\",\"fast_vector_fsqrt\",\"fma\",\"fsgsbase\",\"fsrm\",\"fxsr\",\"gfni\",\"idivq_to_divl\",\"invpcid\",\"lzcnt\",\"macrofusion\",\"mmx\",\"movbe\",\"mwaitx\",\"nopl\",\"pclmul\",\"pku\",\"popcnt\",\"prfchw\",\"rdpid\",\"rdpru\",\"rdrnd\",\"rdseed\",\"sahf\",\"sbb_dep_breaking\",\"sha\",\"shstk\",\"smap\",\"smep\",\"sse\",\"sse2\",\"sse3\",\"sse4_1\",\"sse4_2\",\"sse4a\",\"ssse3\",\"vaes\",\"vpclmulqdq\",\"vzeroupper\",\"wbnoinvd\",\"x87\",\"xsave\",\"xsavec\",\"xsaveopt\",\"xsaves\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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
(@_root_.Air2Lean.NameBlocks.mk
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
"slices.Color"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat))))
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
"Empty"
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
"TooLong"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))))))

noncomputable def source_19 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_17_1
"x86_64"
"linux"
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
"64bit"
(@_root_.List.cons
@_root_.String
"adx"
(@_root_.List.cons
@_root_.String
"aes"
(@_root_.List.cons
@_root_.String
"allow_light_256_bit"
(@_root_.List.cons
@_root_.String
"avx"
(@_root_.List.cons
@_root_.String
"avx2"
(@_root_.List.cons
@_root_.String
"avx512bf16"
(@_root_.List.cons
@_root_.String
"avx512bitalg"
(@_root_.List.cons
@_root_.String
"avx512bw"
(@_root_.List.cons
@_root_.String
"avx512cd"
(@_root_.List.cons
@_root_.String
"avx512dq"
(@_root_.List.cons
@_root_.String
"avx512f"
(@_root_.List.cons
@_root_.String
"avx512ifma"
(@_root_.List.cons
@_root_.String
"avx512vbmi"
(@_root_.List.cons
@_root_.String
"avx512vbmi2"
(@_root_.List.cons
@_root_.String
"avx512vl"
(@_root_.List.cons
@_root_.String
"avx512vnni"
(@_root_.List.cons
@_root_.String
"avx512vpopcntdq"
(@_root_.List.cons
@_root_.String
"bmi"
(@_root_.List.cons
@_root_.String
"bmi2"
(@_root_.List.cons
@_root_.String
"branchfusion"
(@_root_.List.cons
@_root_.String
"clflushopt"
(@_root_.List.cons
@_root_.String
"clwb"
(@_root_.List.cons
@_root_.String
"clzero"
(@_root_.List.cons
@_root_.String
"cmov"
(@_root_.List.cons
@_root_.String
"crc32"
(@_root_.List.cons
@_root_.String
"cx16"
(@_root_.List.cons
@_root_.String
"cx8"
(@_root_.List.cons
@_root_.String
"f16c"
(@_root_.List.cons
@_root_.String
"fast_15bytenop"
(@_root_.List.cons
@_root_.String
"fast_bextr"
(@_root_.List.cons
@_root_.String
"fast_dpwssd"
(@_root_.List.cons
@_root_.String
"fast_imm16"
(@_root_.List.cons
@_root_.String
"fast_lzcnt"
(@_root_.List.cons
@_root_.String
"fast_movbe"
(@_root_.List.cons
@_root_.String
"fast_scalar_fsqrt"
(@_root_.List.cons
@_root_.String
"fast_scalar_shift_masks"
(@_root_.List.cons
@_root_.String
"fast_variable_perlane_shuffle"
(@_root_.List.cons
@_root_.String
"fast_vector_fsqrt"
(@_root_.List.cons
@_root_.String
"fma"
(@_root_.List.cons
@_root_.String
"fsgsbase"
(@_root_.List.cons
@_root_.String
"fsrm"
(@_root_.List.cons
@_root_.String
"fxsr"
(@_root_.List.cons
@_root_.String
"gfni"
(@_root_.List.cons
@_root_.String
"idivq_to_divl"
(@_root_.List.cons
@_root_.String
"invpcid"
(@_root_.List.cons
@_root_.String
"lzcnt"
(@_root_.List.cons
@_root_.String
"macrofusion"
(@_root_.List.cons
@_root_.String
"mmx"
(@_root_.List.cons
@_root_.String
"movbe"
(@_root_.List.cons
@_root_.String
"mwaitx"
(@_root_.List.cons
@_root_.String
"nopl"
(@_root_.List.cons
@_root_.String
"pclmul"
(@_root_.List.cons
@_root_.String
"pku"
(@_root_.List.cons
@_root_.String
"popcnt"
(@_root_.List.cons
@_root_.String
"prfchw"
(@_root_.List.cons
@_root_.String
"rdpid"
(@_root_.List.cons
@_root_.String
"rdpru"
(@_root_.List.cons
@_root_.String
"rdrnd"
(@_root_.List.cons
@_root_.String
"rdseed"
(@_root_.List.cons
@_root_.String
"sahf"
(@_root_.List.cons
@_root_.String
"sbb_dep_breaking"
(@_root_.List.cons
@_root_.String
"sha"
(@_root_.List.cons
@_root_.String
"shstk"
(@_root_.List.cons
@_root_.String
"smap"
(@_root_.List.cons
@_root_.String
"smep"
(@_root_.List.cons
@_root_.String
"sse"
(@_root_.List.cons
@_root_.String
"sse2"
(@_root_.List.cons
@_root_.String
"sse3"
(@_root_.List.cons
@_root_.String
"sse4_1"
(@_root_.List.cons
@_root_.String
"sse4_2"
(@_root_.List.cons
@_root_.String
"sse4a"
(@_root_.List.cons
@_root_.String
"ssse3"
(@_root_.List.cons
@_root_.String
"vaes"
(@_root_.List.cons
@_root_.String
"vpclmulqdq"
(@_root_.List.cons
@_root_.String
"vzeroupper"
(@_root_.List.cons
@_root_.String
"wbnoinvd"
(@_root_.List.cons
@_root_.String
"x87"
(@_root_.List.cons
@_root_.String
"xsave"
(@_root_.List.cons
@_root_.String
"xsavec"
(@_root_.List.cons
@_root_.String
"xsaveopt"
(@_root_.List.cons
@_root_.String
"xsaves"
(@_root_.List.nil
@_root_.String))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
(@_root_.Option.some
@_root_.Bool
@_root_.Bool.false)
@_root_.Air2Lean.FloatSemantics.ieee)
"slices.sumSlice"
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
(nat_lit 25)
(@_root_.instOfNatNat
(nat_lit 25)))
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
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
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
(nat_lit 26)
(@_root_.instOfNatNat
(nat_lit 26)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"t")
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
@_root_.Air2Lean.Op.alloc)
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3))))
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
(nat_lit 27)
(@_root_.instOfNatNat
(nat_lit 27)))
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.sliceLen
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
(@_root_.Air2Lean.Op.block
(@_root_.List.toArray
@_root_.Air2Lean.Inst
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3))))))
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
(@_root_.Air2Lean.Op.block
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.bitcast
@_root_.Bool.false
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
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.bitcast
@_root_.Bool.false
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5))))))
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
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.cmp
@_root_.Air2Lean.CmpOp.lt
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10))))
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
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.Air2Lean.Op.condBr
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.sliceElemVal
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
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
(nat_lit 28)
(@_root_.instOfNatNat
(nat_lit 28)))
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
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14)))))))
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
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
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
(nat_lit 30)
(@_root_.instOfNatNat
(nat_lit 30)))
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.arith
@_root_.Air2Lean.ArithOp.add
@_root_.Air2Lean.Mode.checked
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15))))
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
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
(nat_lit 31)
(@_root_.instOfNatNat
(nat_lit 31)))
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
(nat_lit 32)
(@_root_.instOfNatNat
(nat_lit 32)))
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
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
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
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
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
(nat_lit 20)
(@_root_.instOfNatNat
(nat_lit 20)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.arith
@_root_.Air2Lean.ArithOp.add
@_root_.Air2Lean.Mode.unchecked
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
(nat_lit 1)
(@_root_.instOfNat
(nat_lit 1))))))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.Air2Lean.Op.repeat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))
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
(nat_lit 23)
(@_root_.instOfNatNat
(nat_lit 23)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))))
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
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 23)
(@_root_.instOfNatNat
(nat_lit 23))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Ty
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"slice"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5))))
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
(@_root_.List.nil
@_root_.Air2Lean.Ty)))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
"slices.sumSlice"
(@_root_.Option.some
@_root_.String
"root")
"slices.sumSlice"
(@_root_.Option.none
@_root_.String))
(@_root_.List.nil
@_root_.Air2Lean.Identity.Record)))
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
"linux"
(@_root_.Option.some
@_root_.String
"[\"0.17.1\",\"x86_64-linux.5.10...7.2-gnu.2.31\",\"gnu\",\"znver4\",[\"64bit\",\"adx\",\"aes\",\"allow_light_256_bit\",\"avx\",\"avx2\",\"avx512bf16\",\"avx512bitalg\",\"avx512bw\",\"avx512cd\",\"avx512dq\",\"avx512f\",\"avx512ifma\",\"avx512vbmi\",\"avx512vbmi2\",\"avx512vl\",\"avx512vnni\",\"avx512vpopcntdq\",\"bmi\",\"bmi2\",\"branchfusion\",\"clflushopt\",\"clwb\",\"clzero\",\"cmov\",\"crc32\",\"cx16\",\"cx8\",\"f16c\",\"fast_15bytenop\",\"fast_bextr\",\"fast_dpwssd\",\"fast_imm16\",\"fast_lzcnt\",\"fast_movbe\",\"fast_scalar_fsqrt\",\"fast_scalar_shift_masks\",\"fast_variable_perlane_shuffle\",\"fast_vector_fsqrt\",\"fma\",\"fsgsbase\",\"fsrm\",\"fxsr\",\"gfni\",\"idivq_to_divl\",\"invpcid\",\"lzcnt\",\"macrofusion\",\"mmx\",\"movbe\",\"mwaitx\",\"nopl\",\"pclmul\",\"pku\",\"popcnt\",\"prfchw\",\"rdpid\",\"rdpru\",\"rdrnd\",\"rdseed\",\"sahf\",\"sbb_dep_breaking\",\"sha\",\"shstk\",\"smap\",\"smep\",\"sse\",\"sse2\",\"sse3\",\"sse4_1\",\"sse4_2\",\"sse4a\",\"ssse3\",\"vaes\",\"vpclmulqdq\",\"vzeroupper\",\"wbnoinvd\",\"x87\",\"xsave\",\"xsavec\",\"xsaveopt\",\"xsaves\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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
(@_root_.Air2Lean.NameBlocks.mk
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
"slices.Color"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat))))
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
"Empty"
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
"TooLong"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))))))

noncomputable def source_20 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_17_1
"x86_64"
"linux"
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
"64bit"
(@_root_.List.cons
@_root_.String
"adx"
(@_root_.List.cons
@_root_.String
"aes"
(@_root_.List.cons
@_root_.String
"allow_light_256_bit"
(@_root_.List.cons
@_root_.String
"avx"
(@_root_.List.cons
@_root_.String
"avx2"
(@_root_.List.cons
@_root_.String
"avx512bf16"
(@_root_.List.cons
@_root_.String
"avx512bitalg"
(@_root_.List.cons
@_root_.String
"avx512bw"
(@_root_.List.cons
@_root_.String
"avx512cd"
(@_root_.List.cons
@_root_.String
"avx512dq"
(@_root_.List.cons
@_root_.String
"avx512f"
(@_root_.List.cons
@_root_.String
"avx512ifma"
(@_root_.List.cons
@_root_.String
"avx512vbmi"
(@_root_.List.cons
@_root_.String
"avx512vbmi2"
(@_root_.List.cons
@_root_.String
"avx512vl"
(@_root_.List.cons
@_root_.String
"avx512vnni"
(@_root_.List.cons
@_root_.String
"avx512vpopcntdq"
(@_root_.List.cons
@_root_.String
"bmi"
(@_root_.List.cons
@_root_.String
"bmi2"
(@_root_.List.cons
@_root_.String
"branchfusion"
(@_root_.List.cons
@_root_.String
"clflushopt"
(@_root_.List.cons
@_root_.String
"clwb"
(@_root_.List.cons
@_root_.String
"clzero"
(@_root_.List.cons
@_root_.String
"cmov"
(@_root_.List.cons
@_root_.String
"crc32"
(@_root_.List.cons
@_root_.String
"cx16"
(@_root_.List.cons
@_root_.String
"cx8"
(@_root_.List.cons
@_root_.String
"f16c"
(@_root_.List.cons
@_root_.String
"fast_15bytenop"
(@_root_.List.cons
@_root_.String
"fast_bextr"
(@_root_.List.cons
@_root_.String
"fast_dpwssd"
(@_root_.List.cons
@_root_.String
"fast_imm16"
(@_root_.List.cons
@_root_.String
"fast_lzcnt"
(@_root_.List.cons
@_root_.String
"fast_movbe"
(@_root_.List.cons
@_root_.String
"fast_scalar_fsqrt"
(@_root_.List.cons
@_root_.String
"fast_scalar_shift_masks"
(@_root_.List.cons
@_root_.String
"fast_variable_perlane_shuffle"
(@_root_.List.cons
@_root_.String
"fast_vector_fsqrt"
(@_root_.List.cons
@_root_.String
"fma"
(@_root_.List.cons
@_root_.String
"fsgsbase"
(@_root_.List.cons
@_root_.String
"fsrm"
(@_root_.List.cons
@_root_.String
"fxsr"
(@_root_.List.cons
@_root_.String
"gfni"
(@_root_.List.cons
@_root_.String
"idivq_to_divl"
(@_root_.List.cons
@_root_.String
"invpcid"
(@_root_.List.cons
@_root_.String
"lzcnt"
(@_root_.List.cons
@_root_.String
"macrofusion"
(@_root_.List.cons
@_root_.String
"mmx"
(@_root_.List.cons
@_root_.String
"movbe"
(@_root_.List.cons
@_root_.String
"mwaitx"
(@_root_.List.cons
@_root_.String
"nopl"
(@_root_.List.cons
@_root_.String
"pclmul"
(@_root_.List.cons
@_root_.String
"pku"
(@_root_.List.cons
@_root_.String
"popcnt"
(@_root_.List.cons
@_root_.String
"prfchw"
(@_root_.List.cons
@_root_.String
"rdpid"
(@_root_.List.cons
@_root_.String
"rdpru"
(@_root_.List.cons
@_root_.String
"rdrnd"
(@_root_.List.cons
@_root_.String
"rdseed"
(@_root_.List.cons
@_root_.String
"sahf"
(@_root_.List.cons
@_root_.String
"sbb_dep_breaking"
(@_root_.List.cons
@_root_.String
"sha"
(@_root_.List.cons
@_root_.String
"shstk"
(@_root_.List.cons
@_root_.String
"smap"
(@_root_.List.cons
@_root_.String
"smep"
(@_root_.List.cons
@_root_.String
"sse"
(@_root_.List.cons
@_root_.String
"sse2"
(@_root_.List.cons
@_root_.String
"sse3"
(@_root_.List.cons
@_root_.String
"sse4_1"
(@_root_.List.cons
@_root_.String
"sse4_2"
(@_root_.List.cons
@_root_.String
"sse4a"
(@_root_.List.cons
@_root_.String
"ssse3"
(@_root_.List.cons
@_root_.String
"vaes"
(@_root_.List.cons
@_root_.String
"vpclmulqdq"
(@_root_.List.cons
@_root_.String
"vzeroupper"
(@_root_.List.cons
@_root_.String
"wbnoinvd"
(@_root_.List.cons
@_root_.String
"x87"
(@_root_.List.cons
@_root_.String
"xsave"
(@_root_.List.cons
@_root_.String
"xsavec"
(@_root_.List.cons
@_root_.String
"xsaveopt"
(@_root_.List.cons
@_root_.String
"xsaves"
(@_root_.List.nil
@_root_.String))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
(@_root_.Option.some
@_root_.Bool
@_root_.Bool.false)
@_root_.Air2Lean.FloatSemantics.ieee)
"slices.sumZ"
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
(nat_lit 26)
(@_root_.instOfNatNat
(nat_lit 26)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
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
(nat_lit 27)
(@_root_.instOfNatNat
(nat_lit 27)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"sum")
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
(nat_lit 28)
(@_root_.instOfNatNat
(nat_lit 28)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.Air2Lean.Op.store
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3))))
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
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
(nat_lit 29)
(@_root_.instOfNatNat
(nat_lit 29)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"i")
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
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
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.loop
(@_root_.List.toArray
@_root_.Air2Lean.Inst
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
(@_root_.Air2Lean.Op.block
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(nat_lit 31)
(@_root_.instOfNatNat
(nat_lit 31)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.Air2Lean.Op.ptrElemVal
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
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
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
(@_root_.Air2Lean.Op.cmp
@_root_.Air2Lean.CmpOp.ne
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9))))
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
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
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.condBr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10))))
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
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
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13)))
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
(nat_lit 33)
(@_root_.instOfNatNat
(nat_lit 33)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.Air2Lean.Op.ptrElemVal
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.intCast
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
(nat_lit 34)
(@_root_.instOfNatNat
(nat_lit 34)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.arith
@_root_.Air2Lean.ArithOp.add
@_root_.Air2Lean.Mode.checked
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12))))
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))))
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(nat_lit 36)
(@_root_.instOfNatNat
(nat_lit 36)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(nat_lit 37)
(@_root_.instOfNatNat
(nat_lit 37)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(nat_lit 38)
(@_root_.instOfNatNat
(nat_lit 38)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.arith
@_root_.Air2Lean.ArithOp.add
@_root_.Air2Lean.Mode.checked
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18))))
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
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
(nat_lit 20)
(@_root_.instOfNatNat
(nat_lit 20)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
@_root_.Air2Lean.Val.void))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))))))))))))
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
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
@_root_.Air2Lean.Val.void))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))))))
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
(@_root_.Air2Lean.Op.repeat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(nat_lit 24)
(@_root_.instOfNatNat
(nat_lit 24)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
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
(nat_lit 40)
(@_root_.instOfNatNat
(nat_lit 40)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 24)
(@_root_.instOfNatNat
(nat_lit 24))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Ty
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"many"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10))))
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7))))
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
(@_root_.Air2Lean.Ty.ptr
"one"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.int
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.bool
(@_root_.List.nil
@_root_.Air2Lean.Ty))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Layout
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
@_root_.Bool.true
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.nil
@_root_.Air2Lean.Layout))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Global
(@_root_.List.nil
@_root_.Air2Lean.Global))
(@_root_.List.toArray
@_root_.Air2Lean.Identity.Record
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"slices.sumZ"
(@_root_.Option.some
@_root_.String
"root")
"slices.sumZ"
(@_root_.Option.none
@_root_.String))
(@_root_.List.nil
@_root_.Air2Lean.Identity.Record)))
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
"linux"
(@_root_.Option.some
@_root_.String
"[\"0.17.1\",\"x86_64-linux.5.10...7.2-gnu.2.31\",\"gnu\",\"znver4\",[\"64bit\",\"adx\",\"aes\",\"allow_light_256_bit\",\"avx\",\"avx2\",\"avx512bf16\",\"avx512bitalg\",\"avx512bw\",\"avx512cd\",\"avx512dq\",\"avx512f\",\"avx512ifma\",\"avx512vbmi\",\"avx512vbmi2\",\"avx512vl\",\"avx512vnni\",\"avx512vpopcntdq\",\"bmi\",\"bmi2\",\"branchfusion\",\"clflushopt\",\"clwb\",\"clzero\",\"cmov\",\"crc32\",\"cx16\",\"cx8\",\"f16c\",\"fast_15bytenop\",\"fast_bextr\",\"fast_dpwssd\",\"fast_imm16\",\"fast_lzcnt\",\"fast_movbe\",\"fast_scalar_fsqrt\",\"fast_scalar_shift_masks\",\"fast_variable_perlane_shuffle\",\"fast_vector_fsqrt\",\"fma\",\"fsgsbase\",\"fsrm\",\"fxsr\",\"gfni\",\"idivq_to_divl\",\"invpcid\",\"lzcnt\",\"macrofusion\",\"mmx\",\"movbe\",\"mwaitx\",\"nopl\",\"pclmul\",\"pku\",\"popcnt\",\"prfchw\",\"rdpid\",\"rdpru\",\"rdrnd\",\"rdseed\",\"sahf\",\"sbb_dep_breaking\",\"sha\",\"shstk\",\"smap\",\"smep\",\"sse\",\"sse2\",\"sse3\",\"sse4_1\",\"sse4_2\",\"sse4a\",\"ssse3\",\"vaes\",\"vpclmulqdq\",\"vzeroupper\",\"wbnoinvd\",\"x87\",\"xsave\",\"xsavec\",\"xsaveopt\",\"xsaves\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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
(@_root_.Air2Lean.NameBlocks.mk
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
"slices.Color"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat))))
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
"Empty"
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
"TooLong"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))))))

noncomputable def source_21 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_17_1
"x86_64"
"linux"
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
"64bit"
(@_root_.List.cons
@_root_.String
"adx"
(@_root_.List.cons
@_root_.String
"aes"
(@_root_.List.cons
@_root_.String
"allow_light_256_bit"
(@_root_.List.cons
@_root_.String
"avx"
(@_root_.List.cons
@_root_.String
"avx2"
(@_root_.List.cons
@_root_.String
"avx512bf16"
(@_root_.List.cons
@_root_.String
"avx512bitalg"
(@_root_.List.cons
@_root_.String
"avx512bw"
(@_root_.List.cons
@_root_.String
"avx512cd"
(@_root_.List.cons
@_root_.String
"avx512dq"
(@_root_.List.cons
@_root_.String
"avx512f"
(@_root_.List.cons
@_root_.String
"avx512ifma"
(@_root_.List.cons
@_root_.String
"avx512vbmi"
(@_root_.List.cons
@_root_.String
"avx512vbmi2"
(@_root_.List.cons
@_root_.String
"avx512vl"
(@_root_.List.cons
@_root_.String
"avx512vnni"
(@_root_.List.cons
@_root_.String
"avx512vpopcntdq"
(@_root_.List.cons
@_root_.String
"bmi"
(@_root_.List.cons
@_root_.String
"bmi2"
(@_root_.List.cons
@_root_.String
"branchfusion"
(@_root_.List.cons
@_root_.String
"clflushopt"
(@_root_.List.cons
@_root_.String
"clwb"
(@_root_.List.cons
@_root_.String
"clzero"
(@_root_.List.cons
@_root_.String
"cmov"
(@_root_.List.cons
@_root_.String
"crc32"
(@_root_.List.cons
@_root_.String
"cx16"
(@_root_.List.cons
@_root_.String
"cx8"
(@_root_.List.cons
@_root_.String
"f16c"
(@_root_.List.cons
@_root_.String
"fast_15bytenop"
(@_root_.List.cons
@_root_.String
"fast_bextr"
(@_root_.List.cons
@_root_.String
"fast_dpwssd"
(@_root_.List.cons
@_root_.String
"fast_imm16"
(@_root_.List.cons
@_root_.String
"fast_lzcnt"
(@_root_.List.cons
@_root_.String
"fast_movbe"
(@_root_.List.cons
@_root_.String
"fast_scalar_fsqrt"
(@_root_.List.cons
@_root_.String
"fast_scalar_shift_masks"
(@_root_.List.cons
@_root_.String
"fast_variable_perlane_shuffle"
(@_root_.List.cons
@_root_.String
"fast_vector_fsqrt"
(@_root_.List.cons
@_root_.String
"fma"
(@_root_.List.cons
@_root_.String
"fsgsbase"
(@_root_.List.cons
@_root_.String
"fsrm"
(@_root_.List.cons
@_root_.String
"fxsr"
(@_root_.List.cons
@_root_.String
"gfni"
(@_root_.List.cons
@_root_.String
"idivq_to_divl"
(@_root_.List.cons
@_root_.String
"invpcid"
(@_root_.List.cons
@_root_.String
"lzcnt"
(@_root_.List.cons
@_root_.String
"macrofusion"
(@_root_.List.cons
@_root_.String
"mmx"
(@_root_.List.cons
@_root_.String
"movbe"
(@_root_.List.cons
@_root_.String
"mwaitx"
(@_root_.List.cons
@_root_.String
"nopl"
(@_root_.List.cons
@_root_.String
"pclmul"
(@_root_.List.cons
@_root_.String
"pku"
(@_root_.List.cons
@_root_.String
"popcnt"
(@_root_.List.cons
@_root_.String
"prfchw"
(@_root_.List.cons
@_root_.String
"rdpid"
(@_root_.List.cons
@_root_.String
"rdpru"
(@_root_.List.cons
@_root_.String
"rdrnd"
(@_root_.List.cons
@_root_.String
"rdseed"
(@_root_.List.cons
@_root_.String
"sahf"
(@_root_.List.cons
@_root_.String
"sbb_dep_breaking"
(@_root_.List.cons
@_root_.String
"sha"
(@_root_.List.cons
@_root_.String
"shstk"
(@_root_.List.cons
@_root_.String
"smap"
(@_root_.List.cons
@_root_.String
"smep"
(@_root_.List.cons
@_root_.String
"sse"
(@_root_.List.cons
@_root_.String
"sse2"
(@_root_.List.cons
@_root_.String
"sse3"
(@_root_.List.cons
@_root_.String
"sse4_1"
(@_root_.List.cons
@_root_.String
"sse4_2"
(@_root_.List.cons
@_root_.String
"sse4a"
(@_root_.List.cons
@_root_.String
"ssse3"
(@_root_.List.cons
@_root_.String
"vaes"
(@_root_.List.cons
@_root_.String
"vpclmulqdq"
(@_root_.List.cons
@_root_.String
"vzeroupper"
(@_root_.List.cons
@_root_.String
"wbnoinvd"
(@_root_.List.cons
@_root_.String
"x87"
(@_root_.List.cons
@_root_.String
"xsave"
(@_root_.List.cons
@_root_.String
"xsavec"
(@_root_.List.cons
@_root_.String
"xsaveopt"
(@_root_.List.cons
@_root_.String
"xsaves"
(@_root_.List.nil
@_root_.String))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
(@_root_.Option.some
@_root_.Bool
@_root_.Bool.false)
@_root_.Air2Lean.FloatSemantics.ieee)
"slices.total"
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
(@_root_.Air2Lean.Op.arrayToSlice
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"slices.sumSlice"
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Ty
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
(@_root_.Air2Lean.Ty.int
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 32)
(@_root_.instOfNatNat
(nat_lit 32))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.void
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"slice"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn ([]const u32) u32")
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.noreturn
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
@_root_.Bool.false)
(@_root_.List.nil
@_root_.Air2Lean.Ty)))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Layout
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Air2Lean.Layout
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
"slices.total"
(@_root_.Option.some
@_root_.String
"root")
"slices.total"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"slices.sumSlice"
(@_root_.Option.some
@_root_.String
"root")
"slices.sumSlice"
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
"linux"
(@_root_.Option.some
@_root_.String
"[\"0.17.1\",\"x86_64-linux.5.10...7.2-gnu.2.31\",\"gnu\",\"znver4\",[\"64bit\",\"adx\",\"aes\",\"allow_light_256_bit\",\"avx\",\"avx2\",\"avx512bf16\",\"avx512bitalg\",\"avx512bw\",\"avx512cd\",\"avx512dq\",\"avx512f\",\"avx512ifma\",\"avx512vbmi\",\"avx512vbmi2\",\"avx512vl\",\"avx512vnni\",\"avx512vpopcntdq\",\"bmi\",\"bmi2\",\"branchfusion\",\"clflushopt\",\"clwb\",\"clzero\",\"cmov\",\"crc32\",\"cx16\",\"cx8\",\"f16c\",\"fast_15bytenop\",\"fast_bextr\",\"fast_dpwssd\",\"fast_imm16\",\"fast_lzcnt\",\"fast_movbe\",\"fast_scalar_fsqrt\",\"fast_scalar_shift_masks\",\"fast_variable_perlane_shuffle\",\"fast_vector_fsqrt\",\"fma\",\"fsgsbase\",\"fsrm\",\"fxsr\",\"gfni\",\"idivq_to_divl\",\"invpcid\",\"lzcnt\",\"macrofusion\",\"mmx\",\"movbe\",\"mwaitx\",\"nopl\",\"pclmul\",\"pku\",\"popcnt\",\"prfchw\",\"rdpid\",\"rdpru\",\"rdrnd\",\"rdseed\",\"sahf\",\"sbb_dep_breaking\",\"sha\",\"shstk\",\"smap\",\"smep\",\"sse\",\"sse2\",\"sse3\",\"sse4_1\",\"sse4_2\",\"sse4a\",\"ssse3\",\"vaes\",\"vpclmulqdq\",\"vzeroupper\",\"wbnoinvd\",\"x87\",\"xsave\",\"xsavec\",\"xsaveopt\",\"xsaves\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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
(@_root_.Air2Lean.NameBlocks.mk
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
"slices.Color"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat))))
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
"Empty"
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
"TooLong"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))))))

/-- The complete original translation input, before certificate selection. -/
def program : _root_.Air2Lean.Program := { funcs := #[source_0, source_1, source_2, source_3, source_4, source_5, source_6, source_7, source_8, source_9, source_10, source_11, source_12, source_13, source_14, source_15, source_16, source_17, source_18, source_19, source_20, source_21], models := (@_root_.List.toArray
@_root_.Air2Lean.ModelBinding
(@_root_.List.nil
@_root_.Air2Lean.ModelBinding)) }

/-- The program has no registry model (`Sem.Models`). -/
instance : Models program := .empty rfl

instance : ModelsCongr program := .of_empty rfl

/-- A number for each name that the step policies of `program` read (`Eval.nameCode`). -/
def policies_codes : List Nat :=
  [2233915002518015229071, 114872398552159672710679648, 114926199607554545022644075, 137546868562139334339239779, 142579940821649201336489072, 153907394371950933671370871, 35335772326732769042010979041, 37251392950198559719621561021, 37273974853000873959621912260, 8419646264839404230179591780397, 8421304183184939139659021232442, 9735133537288766137210414393127, 2186028125612837722931057558976443, 561467093459283312852915587944135173, 561679788263752010758178441563630813, 605379263000750926216908791622348812, 633070290498059564098006332209177584, 144351705585730138620553743080152987489, 154151026413876043717160214799347135862, 40352451763936300812266720264959087605744, 10746110521682587172233062424574706101442122, 709367179547126329495086167955576875661750549992, 6199331197749470612017795503007701918219069548272459952289830749683050369242178230850454957889609962310952223443965698856566012114, 6199957048817306120353294712975058044451404407761006981716159337152272210592062576905323022092485624645938320637927528064183367381, 24490128848725650999669596583062193465621392662408128341183599243667437462459934266464132652224880880578993581194349158913492460727711460465, 6118978058509705123672597648355757982780981282177252900109031620061379400135795343579335486612466673756435721230675760241138431770329385213915, 102825227257739535691367269608498166495152046957393292605082108071756808479127291791883085423720721722416881481457792916069225566971347510190732923135, 37166178481357169032934951998618970128272521738077898743377761789088907682587478636237734324538138535204894839802319105842603064589606333173255277062411519310901471597532626522730773164045]

theorem policies_row_0 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_0
    ⟨0, true, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_1 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_1
    ⟨4, true, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_2 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_2
    ⟨11, true, false, false, false, [], [], [23]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_3 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_3
    ⟨8, true, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_4 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_4
    ⟨17, true, false, false, false, [], [], [25]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_5 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_5
    ⟨5, true, false, false, false, [], [], [24, 22]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_6 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_6
    ⟨19, true, false, false, false, [], [], [23, 23, 24]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_7 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_7
    ⟨18, false, false, false, false, [], [], [23]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_8 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_8
    ⟨14, true, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_9 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_9
    ⟨3, true, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_10 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_10
    ⟨21, true, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_11 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_11
    ⟨7, true, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_12 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_12
    ⟨16, true, false, false, false, [], [], [23]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_13 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_13
    ⟨15, true, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_14 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_14
    ⟨12, true, false, false, false, [], [], [23, 23, 23, 23]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_15 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_15
    ⟨10, true, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_16 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_16
    ⟨20, true, false, false, false, [], [], [23]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_17 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_17
    ⟨1, true, false, false, false, [], [], [26, 23, 27]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_18 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_18
    ⟨9, true, false, false, false, [13], [], [26, 23, 13]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_19 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_19
    ⟨13, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_20 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_20
    ⟨2, true, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_21 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_21
    ⟨6, true, false, false, false, [13], [], [13]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

/-- The rows of the functions of `program`. -/
def policies_rows : List _root_.Air2Lean.Eval.Fn :=
  [⟨0, true, false, false, false, [], [], []⟩,
    ⟨4, true, false, false, false, [], [], []⟩,
    ⟨11, true, false, false, false, [], [], [23]⟩,
    ⟨8, true, false, false, false, [], [], []⟩,
    ⟨17, true, false, false, false, [], [], [25]⟩,
    ⟨5, true, false, false, false, [], [], [24, 22]⟩,
    ⟨19, true, false, false, false, [], [], [23, 23, 24]⟩,
    ⟨18, false, false, false, false, [], [], [23]⟩,
    ⟨14, true, false, false, false, [], [], []⟩,
    ⟨3, true, false, false, false, [], [], []⟩,
    ⟨21, true, false, false, false, [], [], []⟩,
    ⟨7, true, false, false, false, [], [], []⟩,
    ⟨16, true, false, false, false, [], [], [23]⟩,
    ⟨15, true, false, false, false, [], [], []⟩,
    ⟨12, true, false, false, false, [], [], [23, 23, 23, 23]⟩,
    ⟨10, true, false, false, false, [], [], []⟩,
    ⟨20, true, false, false, false, [], [], [23]⟩,
    ⟨1, true, false, false, false, [], [], [26, 23, 27]⟩,
    ⟨9, true, false, false, false, [13], [], [26, 23, 13]⟩,
    ⟨13, false, false, false, false, [], [], []⟩,
    ⟨2, true, false, false, false, [], [], []⟩,
    ⟨6, true, false, false, false, [13], [], [13]⟩]

set_option maxHeartbeats 400000 in
theorem policies_table : _root_.Air2Lean.Eval.policies policies_codes.length policies_rows [] [] =
    [⟨true, false, false⟩,
      ⟨true, false, false⟩,
      ⟨true, false, false⟩,
      ⟨true, false, false⟩,
      ⟨true, false, false⟩,
      ⟨true, false, false⟩,
      ⟨true, false, false⟩,
      ⟨false, false, false⟩,
      ⟨true, false, false⟩,
      ⟨true, false, false⟩,
      ⟨true, false, false⟩,
      ⟨true, false, false⟩,
      ⟨true, false, false⟩,
      ⟨true, false, false⟩,
      ⟨true, false, false⟩,
      ⟨true, false, false⟩,
      ⟨true, false, false⟩,
      ⟨true, false, false⟩,
      ⟨true, false, false⟩,
      ⟨false, false, false⟩,
      ⟨true, false, false⟩,
      ⟨true, false, false⟩] :=
  _root_.Air2Lean.Eval.policies_of (by decide +kernel)

theorem policies_order : _root_.Air2Lean.Eval.increasing policies_codes = true := by decide +kernel

theorem policies_all : _root_.Air2Lean.Eval.Rows policies_codes (_root_.Air2Lean.Eval.refs program.funcs) program.funcs.toList policies_rows :=
  ⟨policies_row_0, policies_row_1, policies_row_2, policies_row_3, policies_row_4, policies_row_5, policies_row_6, policies_row_7, policies_row_8, policies_row_9, policies_row_10, policies_row_11, policies_row_12, policies_row_13, policies_row_14, policies_row_15, policies_row_16, policies_row_17, policies_row_18, policies_row_19, policies_row_20, policies_row_21, trivial⟩

theorem policies_names : (program.funcs.toList.map (·.name)).Nodup :=
  _root_.Air2Lean.Eval.names_nodup policies_order policies_all (by decide +kernel)

set_option maxHeartbeats 400000 in
theorem policies : program.tickPolicies =
    #[("slices.at", { loop := true, entry := false, frame := false }),
      ("slices.bump", { loop := true, entry := false, frame := false }),
      ("slices.bumpAt", { loop := true, entry := false, frame := false }),
      ("slices.clear", { loop := true, entry := false, frame := false }),
      ("slices.colorName", { loop := true, entry := false, frame := false }),
      ("slices.copy", { loop := true, entry := false, frame := false }),
      ("slices.copyWithin", { loop := true, entry := false, frame := false }),
      ("slices.factorial", { loop := false, entry := false, frame := false }),
      ("slices.failName", { loop := true, entry := false, frame := false }),
      ("slices.fill", { loop := true, entry := false, frame := false }),
      ("slices.indexOfScalar", { loop := true, entry := false, frame := false }),
      ("slices.lenOr", { loop := true, entry := false, frame := false }),
      ("slices.localArr", { loop := true, entry := false, frame := false }),
      ("slices.prevItem", { loop := true, entry := false, frame := false }),
      ("slices.reverse", { loop := true, entry := false, frame := false }),
      ("slices.second", { loop := true, entry := false, frame := false }),
      ("slices.sentinelArr", { loop := true, entry := false, frame := false }),
      ("slices.subZ", { loop := true, entry := false, frame := false }),
      ("slices.sumMid", { loop := true, entry := false, frame := false }),
      ("slices.sumSlice", { loop := false, entry := false, frame := false }),
      ("slices.sumZ", { loop := true, entry := false, frame := false }),
      ("slices.total", { loop := true, entry := false, frame := false })] :=
  _root_.Air2Lean.Eval.tickPolicies_of policies_order rfl policies_all
    (by decide +kernel) (by decide +kernel) rfl policies_table

/-- The decoded canonical AIR of `slices.at` in the original program. -/
def air_at : _root_.Air2Lean.Func := source_0

theorem lookup_at : program.lookup "slices.at" = some air_at :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 0 rfl rfl
theorem tick_at : program.tickPolicy "slices.at" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 0 rfl
theorem policy_at : program.ticked "slices.at" = true := congrArg _root_.Air2Lean.TickPolicy.loop tick_at
theorem entry_at : program.entryTicked "slices.at" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_at
theorem frame_at : program.framed "slices.at" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_at

/-- The decoded canonical AIR of `slices.bump` in the original program. -/
def air_bump : _root_.Air2Lean.Func := source_1

theorem lookup_bump : program.lookup "slices.bump" = some air_bump :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 1 rfl rfl
theorem tick_bump : program.tickPolicy "slices.bump" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 1 rfl
theorem policy_bump : program.ticked "slices.bump" = true := congrArg _root_.Air2Lean.TickPolicy.loop tick_bump
theorem entry_bump : program.entryTicked "slices.bump" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_bump
theorem frame_bump : program.framed "slices.bump" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_bump

/-- The decoded canonical AIR of `slices.bumpAt` in the original program. -/
def air_bumpAt : _root_.Air2Lean.Func := source_2

theorem lookup_bumpAt : program.lookup "slices.bumpAt" = some air_bumpAt :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 2 rfl rfl
theorem tick_bumpAt : program.tickPolicy "slices.bumpAt" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 2 rfl
theorem policy_bumpAt : program.ticked "slices.bumpAt" = true := congrArg _root_.Air2Lean.TickPolicy.loop tick_bumpAt
theorem entry_bumpAt : program.entryTicked "slices.bumpAt" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_bumpAt
theorem frame_bumpAt : program.framed "slices.bumpAt" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_bumpAt

/-- The decoded canonical AIR of `slices.clear` in the original program. -/
def air_clear : _root_.Air2Lean.Func := source_3

theorem lookup_clear : program.lookup "slices.clear" = some air_clear :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 3 rfl rfl
theorem tick_clear : program.tickPolicy "slices.clear" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 3 rfl
theorem policy_clear : program.ticked "slices.clear" = true := congrArg _root_.Air2Lean.TickPolicy.loop tick_clear
theorem entry_clear : program.entryTicked "slices.clear" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_clear
theorem frame_clear : program.framed "slices.clear" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_clear

/-- The decoded canonical AIR of `slices.colorName` in the original program. -/
def air_colorName : _root_.Air2Lean.Func := source_4

theorem lookup_colorName : program.lookup "slices.colorName" = some air_colorName :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 4 rfl rfl
theorem tick_colorName : program.tickPolicy "slices.colorName" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 4 rfl
theorem policy_colorName : program.ticked "slices.colorName" = true := congrArg _root_.Air2Lean.TickPolicy.loop tick_colorName
theorem entry_colorName : program.entryTicked "slices.colorName" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_colorName
theorem frame_colorName : program.framed "slices.colorName" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_colorName

/-- The decoded canonical AIR of `slices.copy` in the original program. -/
def air_copy : _root_.Air2Lean.Func := source_5

theorem lookup_copy : program.lookup "slices.copy" = some air_copy :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 5 rfl rfl
theorem tick_copy : program.tickPolicy "slices.copy" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 5 rfl
theorem policy_copy : program.ticked "slices.copy" = true := congrArg _root_.Air2Lean.TickPolicy.loop tick_copy
theorem entry_copy : program.entryTicked "slices.copy" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_copy
theorem frame_copy : program.framed "slices.copy" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_copy

/-- The decoded canonical AIR of `slices.copyWithin` in the original program. -/
def air_copyWithin : _root_.Air2Lean.Func := source_6

theorem lookup_copyWithin : program.lookup "slices.copyWithin" = some air_copyWithin :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 6 rfl rfl
theorem tick_copyWithin : program.tickPolicy "slices.copyWithin" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 6 rfl
theorem policy_copyWithin : program.ticked "slices.copyWithin" = true := congrArg _root_.Air2Lean.TickPolicy.loop tick_copyWithin
theorem entry_copyWithin : program.entryTicked "slices.copyWithin" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_copyWithin
theorem frame_copyWithin : program.framed "slices.copyWithin" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_copyWithin

/-- The decoded canonical AIR of `slices.factorial` in the original program. -/
def air_factorial : _root_.Air2Lean.Func := source_7

theorem lookup_factorial : program.lookup "slices.factorial" = some air_factorial :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 7 rfl rfl
theorem tick_factorial : program.tickPolicy "slices.factorial" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 7 rfl
theorem policy_factorial : program.ticked "slices.factorial" = false := congrArg _root_.Air2Lean.TickPolicy.loop tick_factorial
theorem entry_factorial : program.entryTicked "slices.factorial" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_factorial
theorem frame_factorial : program.framed "slices.factorial" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_factorial

/-- The decoded canonical AIR of `slices.failName` in the original program. -/
def air_failName : _root_.Air2Lean.Func := source_8

theorem lookup_failName : program.lookup "slices.failName" = some air_failName :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 8 rfl rfl
theorem tick_failName : program.tickPolicy "slices.failName" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 8 rfl
theorem policy_failName : program.ticked "slices.failName" = true := congrArg _root_.Air2Lean.TickPolicy.loop tick_failName
theorem entry_failName : program.entryTicked "slices.failName" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_failName
theorem frame_failName : program.framed "slices.failName" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_failName

/-- The decoded canonical AIR of `slices.fill` in the original program. -/
def air_fill : _root_.Air2Lean.Func := source_9

theorem lookup_fill : program.lookup "slices.fill" = some air_fill :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 9 rfl rfl
theorem tick_fill : program.tickPolicy "slices.fill" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 9 rfl
theorem policy_fill : program.ticked "slices.fill" = true := congrArg _root_.Air2Lean.TickPolicy.loop tick_fill
theorem entry_fill : program.entryTicked "slices.fill" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_fill
theorem frame_fill : program.framed "slices.fill" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_fill

/-- The decoded canonical AIR of `slices.indexOfScalar` in the original program. -/
def air_indexOfScalar : _root_.Air2Lean.Func := source_10

theorem lookup_indexOfScalar : program.lookup "slices.indexOfScalar" = some air_indexOfScalar :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 10 rfl rfl
theorem tick_indexOfScalar : program.tickPolicy "slices.indexOfScalar" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 10 rfl
theorem policy_indexOfScalar : program.ticked "slices.indexOfScalar" = true := congrArg _root_.Air2Lean.TickPolicy.loop tick_indexOfScalar
theorem entry_indexOfScalar : program.entryTicked "slices.indexOfScalar" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_indexOfScalar
theorem frame_indexOfScalar : program.framed "slices.indexOfScalar" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_indexOfScalar

/-- The decoded canonical AIR of `slices.lenOr` in the original program. -/
def air_lenOr : _root_.Air2Lean.Func := source_11

theorem lookup_lenOr : program.lookup "slices.lenOr" = some air_lenOr :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 11 rfl rfl
theorem tick_lenOr : program.tickPolicy "slices.lenOr" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 11 rfl
theorem policy_lenOr : program.ticked "slices.lenOr" = true := congrArg _root_.Air2Lean.TickPolicy.loop tick_lenOr
theorem entry_lenOr : program.entryTicked "slices.lenOr" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_lenOr
theorem frame_lenOr : program.framed "slices.lenOr" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_lenOr

/-- The decoded canonical AIR of `slices.localArr` in the original program. -/
def air_localArr : _root_.Air2Lean.Func := source_12

theorem lookup_localArr : program.lookup "slices.localArr" = some air_localArr :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 12 rfl rfl
theorem tick_localArr : program.tickPolicy "slices.localArr" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 12 rfl
theorem policy_localArr : program.ticked "slices.localArr" = true := congrArg _root_.Air2Lean.TickPolicy.loop tick_localArr
theorem entry_localArr : program.entryTicked "slices.localArr" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_localArr
theorem frame_localArr : program.framed "slices.localArr" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_localArr

/-- The decoded canonical AIR of `slices.prevItem` in the original program. -/
def air_prevItem : _root_.Air2Lean.Func := source_13

theorem lookup_prevItem : program.lookup "slices.prevItem" = some air_prevItem :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 13 rfl rfl
theorem tick_prevItem : program.tickPolicy "slices.prevItem" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 13 rfl
theorem policy_prevItem : program.ticked "slices.prevItem" = true := congrArg _root_.Air2Lean.TickPolicy.loop tick_prevItem
theorem entry_prevItem : program.entryTicked "slices.prevItem" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_prevItem
theorem frame_prevItem : program.framed "slices.prevItem" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_prevItem

/-- The decoded canonical AIR of `slices.second` in the original program. -/
def air_second : _root_.Air2Lean.Func := source_15

theorem lookup_second : program.lookup "slices.second" = some air_second :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 15 rfl rfl
theorem tick_second : program.tickPolicy "slices.second" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 15 rfl
theorem policy_second : program.ticked "slices.second" = true := congrArg _root_.Air2Lean.TickPolicy.loop tick_second
theorem entry_second : program.entryTicked "slices.second" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_second
theorem frame_second : program.framed "slices.second" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_second

/-- The decoded canonical AIR of `slices.sentinelArr` in the original program. -/
def air_sentinelArr : _root_.Air2Lean.Func := source_16

theorem lookup_sentinelArr : program.lookup "slices.sentinelArr" = some air_sentinelArr :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 16 rfl rfl
theorem tick_sentinelArr : program.tickPolicy "slices.sentinelArr" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 16 rfl
theorem policy_sentinelArr : program.ticked "slices.sentinelArr" = true := congrArg _root_.Air2Lean.TickPolicy.loop tick_sentinelArr
theorem entry_sentinelArr : program.entryTicked "slices.sentinelArr" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_sentinelArr
theorem frame_sentinelArr : program.framed "slices.sentinelArr" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_sentinelArr

/-- The decoded canonical AIR of `slices.subZ` in the original program. -/
def air_subZ : _root_.Air2Lean.Func := source_17

theorem lookup_subZ : program.lookup "slices.subZ" = some air_subZ :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 17 rfl rfl
theorem tick_subZ : program.tickPolicy "slices.subZ" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 17 rfl
theorem policy_subZ : program.ticked "slices.subZ" = true := congrArg _root_.Air2Lean.TickPolicy.loop tick_subZ
theorem entry_subZ : program.entryTicked "slices.subZ" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_subZ
theorem frame_subZ : program.framed "slices.subZ" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_subZ

/-- The decoded canonical AIR of `slices.sumMid` in the original program. -/
def air_sumMid : _root_.Air2Lean.Func := source_18

theorem lookup_sumMid : program.lookup "slices.sumMid" = some air_sumMid :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 18 rfl rfl
theorem tick_sumMid : program.tickPolicy "slices.sumMid" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 18 rfl
theorem policy_sumMid : program.ticked "slices.sumMid" = true := congrArg _root_.Air2Lean.TickPolicy.loop tick_sumMid
theorem entry_sumMid : program.entryTicked "slices.sumMid" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_sumMid
theorem frame_sumMid : program.framed "slices.sumMid" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_sumMid

/-- The decoded canonical AIR of `slices.sumSlice` in the original program. -/
def air_sumSlice : _root_.Air2Lean.Func := source_19

theorem lookup_sumSlice : program.lookup "slices.sumSlice" = some air_sumSlice :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 19 rfl rfl
theorem tick_sumSlice : program.tickPolicy "slices.sumSlice" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 19 rfl
theorem policy_sumSlice : program.ticked "slices.sumSlice" = false := congrArg _root_.Air2Lean.TickPolicy.loop tick_sumSlice
theorem entry_sumSlice : program.entryTicked "slices.sumSlice" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_sumSlice
theorem frame_sumSlice : program.framed "slices.sumSlice" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_sumSlice

/-- The decoded canonical AIR of `slices.sumZ` in the original program. -/
def air_sumZ : _root_.Air2Lean.Func := source_20

theorem lookup_sumZ : program.lookup "slices.sumZ" = some air_sumZ :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 20 rfl rfl
theorem tick_sumZ : program.tickPolicy "slices.sumZ" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 20 rfl
theorem policy_sumZ : program.ticked "slices.sumZ" = true := congrArg _root_.Air2Lean.TickPolicy.loop tick_sumZ
theorem entry_sumZ : program.entryTicked "slices.sumZ" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_sumZ
theorem frame_sumZ : program.framed "slices.sumZ" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_sumZ

/-- The decoded canonical AIR of `slices.total` in the original program. -/
def air_total : _root_.Air2Lean.Func := source_21

theorem lookup_total : program.lookup "slices.total" = some air_total :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 21 rfl rfl
theorem tick_total : program.tickPolicy "slices.total" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 21 rfl
theorem policy_total : program.ticked "slices.total" = true := congrArg _root_.Air2Lean.TickPolicy.loop tick_total
theorem entry_total : program.entryTicked "slices.total" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_total
theorem frame_total : program.framed "slices.total" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_total

/-- The enum `slices.Color`: its tag, and the value with a tag. -/
abbrev enum_slices'Color : Type := Slices.Color
def enum_slices'Color.bits (v : enum_slices'Color) : BitVec 2 := Slices.Color.toBits v
def enum_slices'Color.ofBits (x : BitVec 2) : enum_slices'Color := (Slices.Color.ofInt? (Zig.val false x)).getD default
theorem enum_slices'Color.ofBits_bits (v : enum_slices'Color) : enum_slices'Color.ofBits (enum_slices'Color.bits v) = v := by cases v <;> rfl
theorem enum_slices'Color.inv {tag : TyId} {v : Value}
    (h : (valOk (.int false 2) v && valOk (.enum "slices.Color" tag true #[("red", (0 : Int)), ("green", (1 : Int)), ("blue", (2 : Int))]) v) = true) :
    v = .int false 2 (enum_slices'Color.bits (enum_slices'Color.ofBits (v.toBV 2))) := valOk_enum _ _ (by decide) h
theorem enum_slices'Color.named (v : enum_slices'Color) :
    Value.named #[("red", (0 : Int)), ("green", (1 : Int)), ("blue", (2 : Int))] (.int false 2 (enum_slices'Color.bits v)) = Slices.Color.isNamed v := by rw [named_int]; cases v <;> rfl
theorem enum_slices'Color.beq (a b : enum_slices'Color) : (a == b) = (enum_slices'Color.bits a == enum_slices'Color.bits b) := beq_bits enum_slices'Color.ofBits_bits a b
theorem enum_slices'Color.bne (a b : enum_slices'Color) : (a != b) = (enum_slices'Color.bits a != enum_slices'Color.bits b) := congrArg not (enum_slices'Color.beq a b)
theorem enum_slices'Color.toBits (v : enum_slices'Color) : Slices.Color.toBits v = enum_slices'Color.bits v := rfl
theorem enum_slices'Color.ofTags :
    enum_slices'Color.ofBits 0#2 = Slices.Color.red ∧
    enum_slices'Color.ofBits 1#2 = Slices.Color.green ∧
    enum_slices'Color.ofBits 2#2 = Slices.Color.blue := ⟨rfl, rfl, rfl⟩
attribute [local air_sem] enum_slices'Color.ofTags
theorem enum_slices'Color.tags :
    enum_slices'Color.bits Slices.Color.red = 0#2 ∧
    enum_slices'Color.bits Slices.Color.green = 1#2 ∧
    enum_slices'Color.bits Slices.Color.blue = 2#2 := ⟨rfl, rfl, rfl⟩
attribute [local air_sem] enum_slices'Color.tags
attribute [local air_sem] enum_slices'Color.beq enum_slices'Color.bne enum_slices'Color.toBits enum_slices'Color.ofBits_bits enum_slices'Color.named Slices.Color.isNamed

theorem enum_slices'Color.tagName (v : enum_slices'Color) :
    tagNameIn 2 [("red", (0 : Int)), ("green", (1 : Int)), ("blue", (2 : Int))] (enum_slices'Color.bits v) = Value.slice <$> Slices.Color.tagName v := by
  cases v <;> rfl
attribute [local air_sem] enum_slices'Color.tagName

theorem air_at_slots : slotsOf air_at = [] := slotsOf_flat 1 (by decide +kernel)
attribute [local air_sem ↓] air_at_slots

theorem air_bump_slots : slotsOf air_bump = [] := slotsOf_flat 1 (by decide +kernel)
attribute [local air_sem ↓] air_bump_slots

theorem air_bumpAt_slots : slotsOf air_bumpAt = [] := slotsOf_flat 3 (by decide +kernel)
attribute [local air_sem ↓] air_bumpAt_slots

theorem air_clear_name : air_clear.name = "slices.clear" := rfl
theorem air_clear_dialect : air_clear.dialect = { version := Air2Lean.ZigVersion.v0_17_1, arch := "x86_64", os := "linux", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["64bit", "adx", "aes", "allow_light_256_bit", "avx", "avx2", "avx512bf16", "avx512bitalg", "avx512bw", "avx512cd", "avx512dq", "avx512f", "avx512ifma", "avx512vbmi", "avx512vbmi2", "avx512vl", "avx512vnni", "avx512vpopcntdq", "bmi", "bmi2", "branchfusion", "clflushopt", "clwb", "clzero", "cmov", "crc32", "cx16", "cx8", "f16c", "fast_15bytenop", "fast_bextr", "fast_dpwssd", "fast_imm16", "fast_lzcnt", "fast_movbe", "fast_scalar_fsqrt", "fast_scalar_shift_masks", "fast_variable_perlane_shuffle", "fast_vector_fsqrt", "fma", "fsgsbase", "fsrm", "fxsr", "gfni", "idivq_to_divl", "invpcid", "lzcnt", "macrofusion", "mmx", "movbe", "mwaitx", "nopl", "pclmul", "pku", "popcnt", "prfchw", "rdpid", "rdpru", "rdrnd", "rdseed", "sahf", "sbb_dep_breaking", "sha", "shstk", "smap", "smep", "sse", "sse2", "sse3", "sse4_1", "sse4_2", "sse4a", "ssse3", "vaes", "vpclmulqdq", "vzeroupper", "wbnoinvd", "x87", "xsave", "xsavec", "xsaveopt", "xsaves"], linkLibc := (some false), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_clear_body : air_clear.body =
  #[⟨0, 0, (.arg 0)⟩,
    ⟨4, 1, (.line 2)⟩,
    ⟨1, 2, (.sliceLen (.inst 0))⟩,
    ⟨2, 1, (.memset (.inst 0) (.undef 3))⟩,
    ⟨3, 4, (.ret .void)⟩] := rfl
theorem air_clear_types : air_clear.types = #[(.ptr "slice" false 3), .void, (.int false 64), (.int false 16), .noreturn] := rfl
theorem air_clear_layouts : air_clear.layouts = #[{ size := (some 16), align := (some 8), offsets := #[], ptrAlign := (some 2), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 2), align := (some 2), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_clear_params : air_clear.params = #[0] := rfl
theorem air_clear_abiCalls : air_clear.abiCalls = #[] := (rfl)
theorem air_clear_ioModel : air_clear.ioModel = .std := rfl
attribute [local air_sem] air_clear_name air_clear_dialect air_clear_body air_clear_types air_clear_layouts air_clear_params air_clear_abiCalls air_clear_ioModel

theorem air_clear_typed3 (n : Nat) : Typed air_clear (n + 1) 3 (Value.int false 16) (Value.toBV 16) :=
  ((Typed.int (f := air_clear) (n := n + 0) (t := 3) (s := false) (w := 16) rfl) : _)
theorem air_clear_stored3 (n : Nat) :
    Stored air_clear.noBody (n + 1) 3 (Value.int false 16) (inferInstance : Zig.Enc (BitVec 16)) :=
  ((Stored.int (f := air_clear.noBody) (n := n + 0) (t := 3) (s := false) (w := 16) rfl rfl) : _)
theorem air_clear_memset3 (env : Env) (p : Zig.Ptr) (k : BitVec 64) (al : Nat) (v : Val) : memsetAs air_clear env 3 p k al v =
    (do memsetItem air_clear 3 p k al (← StateT.lift (cellVal air_clear env v))) :=
  memsetAs_item ((air_clear_stored3 5).itemEnc_isSome rfl) env p k al v
theorem air_clear_memsetTo3 (p : Zig.Ptr) (k : BitVec 64) (al : Nat) (w : Value) (h : Encodes (Value.int false 16) (Value.toBV 16) w) :
    memsetItem air_clear 3 p k al (some w) = Zig.memset al p k (some ((Value.toBV 16) w)) :=
  (air_clear_stored3 5).memset rfl (air_clear_typed3 5) p k al h
theorem air_clear_memsetUndef3 (p : Zig.Ptr) (k : BitVec 64) (al : Nat) :
    memsetItem air_clear 3 p k al none = Zig.memset (α := (BitVec 16)) al p k none :=
  (air_clear_stored3 5).memset_undef rfl p k al
attribute [local air_sem ↓] air_clear_memset3 air_clear_memsetTo3 air_clear_memsetUndef3

theorem air_clear_slots : slotsOf air_clear = [] := slotsOf_flat 1 (by decide +kernel)
attribute [local air_sem ↓] air_clear_slots

theorem air_colorName_slots : slotsOf air_colorName = [] := slotsOf_flat 3 (by decide +kernel)
attribute [local air_sem ↓] air_colorName_slots

theorem air_copy_slots : slotsOf air_copy = [] := slotsOf_flat 3 (by decide +kernel)
attribute [local air_sem ↓] air_copy_slots

theorem air_copyWithin_slots : slotsOf air_copyWithin = [] := slotsOf_flat 3 (by decide +kernel)
attribute [local air_sem ↓] air_copyWithin_slots

theorem air_factorial_name : air_factorial.name = "slices.factorial" := rfl
theorem air_factorial_dialect : air_factorial.dialect = { version := Air2Lean.ZigVersion.v0_17_1, arch := "x86_64", os := "linux", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["64bit", "adx", "aes", "allow_light_256_bit", "avx", "avx2", "avx512bf16", "avx512bitalg", "avx512bw", "avx512cd", "avx512dq", "avx512f", "avx512ifma", "avx512vbmi", "avx512vbmi2", "avx512vl", "avx512vnni", "avx512vpopcntdq", "bmi", "bmi2", "branchfusion", "clflushopt", "clwb", "clzero", "cmov", "crc32", "cx16", "cx8", "f16c", "fast_15bytenop", "fast_bextr", "fast_dpwssd", "fast_imm16", "fast_lzcnt", "fast_movbe", "fast_scalar_fsqrt", "fast_scalar_shift_masks", "fast_variable_perlane_shuffle", "fast_vector_fsqrt", "fma", "fsgsbase", "fsrm", "fxsr", "gfni", "idivq_to_divl", "invpcid", "lzcnt", "macrofusion", "mmx", "movbe", "mwaitx", "nopl", "pclmul", "pku", "popcnt", "prfchw", "rdpid", "rdpru", "rdrnd", "rdseed", "sahf", "sbb_dep_breaking", "sha", "shstk", "smap", "smep", "sse", "sse2", "sse3", "sse4_1", "sse4_2", "sse4a", "ssse3", "vaes", "vpclmulqdq", "vzeroupper", "wbnoinvd", "x87", "xsave", "xsavec", "xsaveopt", "xsaves"], linkLibc := (some false), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_factorial_body : air_factorial.body =
  #[⟨0, 0, (.arg 0)⟩,
    ⟨9, 2, (.line 2)⟩,
    ⟨1, 3, (.cmp .lt (.inst 0) (.int 0 (8 : Int)))⟩,
    ⟨2, 2, (.block #[⟨3, 4, (.condBr (.inst 1) #[⟨4, 4, (.br 2 .void)⟩] #[⟨5, 4, (.call (.func "debug.FullPanic((function 'defaultPanic')).outOfBounds" true none) #[(.inst 0), (.int 0 (8 : Int))])⟩,
    ⟨6, 4, .unreach⟩])⟩])⟩,
    ⟨7, 1, (.arrayElemVal (.agg 6 #[(.int 1 (1 : Int)), (.int 1 (1 : Int)), (.int 1 (2 : Int)), (.int 1 (6 : Int)), (.int 1 (24 : Int)), (.int 1 (120 : Int)), (.int 1 (720 : Int)), (.int 1 (5040 : Int))]) (.inst 0))⟩,
    ⟨10, 2, (.line 2)⟩,
    ⟨8, 4, (.ret (.inst 7))⟩] := rfl
theorem air_factorial_types : air_factorial.types = #[(.int false 64), (.int false 16), .void, .bool, .noreturn, (.other "fn (usize, usize) noreturn"), (.array 8 1 false)] := rfl
theorem air_factorial_layouts : air_factorial.layouts = #[{ size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 2), align := (some 2), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 16), align := (some 2), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_factorial_params : air_factorial.params = #[0] := rfl
theorem air_factorial_abiCalls : air_factorial.abiCalls = #[] := (rfl)
theorem air_factorial_ioModel : air_factorial.ioModel = .std := rfl
attribute [local air_sem] air_factorial_name air_factorial_dialect air_factorial_body air_factorial_types air_factorial_layouts air_factorial_params air_factorial_abiCalls air_factorial_ioModel

theorem air_factorial_dec6 (v : (Vector (BitVec 16) 8)) : (Value.toArr 8 (Value.toBV 16) (Value.ofArr (Value.int false 16) v)) = v :=
  toArr_ofArr (fun _ => by first | rfl | simp only [air_sem]) v
attribute [local air_sem ↓] air_factorial_dec6

theorem air_factorial_array0 : constAgg air_factorial.noBody (.agg 6 #[(.int 1 (1 : Int)), (.int 1 (1 : Int)), (.int 1 (2 : Int)), (.int 1 (6 : Int)), (.int 1 (24 : Int)), (.int 1 (120 : Int)), (.int 1 (720 : Int)), (.int 1 (5040 : Int))]) =
    pure (Value.ofArr (Value.int false 16) (#v[(1 : BitVec 16), (1 : BitVec 16), (2 : BitVec 16), (6 : BitVec 16), (24 : BitVec 16), (120 : BitVec 16), (720 : BitVec 16), (5040 : BitVec 16)] : Vector (BitVec 16) 8)) := rfl
attribute [local air_sem ↓] air_factorial_array0
attribute [local air_sem high] air_factorial_array0

theorem air_factorial_slots : slotsOf air_factorial = [] := slotsOf_flat 3 (by decide +kernel)
attribute [local air_sem ↓] air_factorial_slots

theorem air_failName_slots : slotsOf air_failName = [] := slotsOf_flat 3 (by decide +kernel)
attribute [local air_sem ↓] air_failName_slots

theorem air_fill_name : air_fill.name = "slices.fill" := rfl
theorem air_fill_dialect : air_fill.dialect = { version := Air2Lean.ZigVersion.v0_17_1, arch := "x86_64", os := "linux", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["64bit", "adx", "aes", "allow_light_256_bit", "avx", "avx2", "avx512bf16", "avx512bitalg", "avx512bw", "avx512cd", "avx512dq", "avx512f", "avx512ifma", "avx512vbmi", "avx512vbmi2", "avx512vl", "avx512vnni", "avx512vpopcntdq", "bmi", "bmi2", "branchfusion", "clflushopt", "clwb", "clzero", "cmov", "crc32", "cx16", "cx8", "f16c", "fast_15bytenop", "fast_bextr", "fast_dpwssd", "fast_imm16", "fast_lzcnt", "fast_movbe", "fast_scalar_fsqrt", "fast_scalar_shift_masks", "fast_variable_perlane_shuffle", "fast_vector_fsqrt", "fma", "fsgsbase", "fsrm", "fxsr", "gfni", "idivq_to_divl", "invpcid", "lzcnt", "macrofusion", "mmx", "movbe", "mwaitx", "nopl", "pclmul", "pku", "popcnt", "prfchw", "rdpid", "rdpru", "rdrnd", "rdseed", "sahf", "sbb_dep_breaking", "sha", "shstk", "smap", "smep", "sse", "sse2", "sse3", "sse4_1", "sse4_2", "sse4a", "ssse3", "vaes", "vpclmulqdq", "vzeroupper", "wbnoinvd", "x87", "xsave", "xsavec", "xsaveopt", "xsaves"], linkLibc := (some false), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_fill_body : air_fill.body =
  #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 1, (.arg 1)⟩,
    ⟨5, 2, (.line 2)⟩,
    ⟨2, 3, (.sliceLen (.inst 0))⟩,
    ⟨3, 2, (.memset (.inst 0) (.inst 1))⟩,
    ⟨4, 4, (.ret .void)⟩] := rfl
theorem air_fill_types : air_fill.types = #[(.ptr "slice" false 1), (.int false 8), .void, (.int false 64), .noreturn] := rfl
theorem air_fill_layouts : air_fill.layouts = #[{ size := (some 16), align := (some 8), offsets := #[], ptrAlign := (some 1), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_fill_params : air_fill.params = #[0, 1] := rfl
theorem air_fill_abiCalls : air_fill.abiCalls = #[] := (rfl)
theorem air_fill_ioModel : air_fill.ioModel = .std := rfl
attribute [local air_sem] air_fill_name air_fill_dialect air_fill_body air_fill_types air_fill_layouts air_fill_params air_fill_abiCalls air_fill_ioModel

theorem air_fill_typed1 (n : Nat) : Typed air_fill (n + 1) 1 (Value.int false 8) (Value.toBV 8) :=
  ((Typed.int (f := air_fill) (n := n + 0) (t := 1) (s := false) (w := 8) rfl) : _)
theorem air_fill_stored1 (n : Nat) :
    Stored air_fill.noBody (n + 1) 1 (Value.int false 8) (inferInstance : Zig.Enc (BitVec 8)) :=
  ((Stored.int (f := air_fill.noBody) (n := n + 0) (t := 1) (s := false) (w := 8) rfl rfl) : _)
theorem air_fill_memset1 (env : Env) (p : Zig.Ptr) (k : BitVec 64) (al : Nat) (v : Val) : memsetAs air_fill env 1 p k al v =
    (do memsetItem air_fill 1 p k al (← StateT.lift (cellVal air_fill env v))) :=
  memsetAs_item ((air_fill_stored1 5).itemEnc_isSome rfl) env p k al v
theorem air_fill_memsetTo1 (p : Zig.Ptr) (k : BitVec 64) (al : Nat) (w : Value) (h : Encodes (Value.int false 8) (Value.toBV 8) w) :
    memsetItem air_fill 1 p k al (some w) = Zig.memset al p k (some ((Value.toBV 8) w)) :=
  (air_fill_stored1 5).memset rfl (air_fill_typed1 5) p k al h
theorem air_fill_memsetUndef1 (p : Zig.Ptr) (k : BitVec 64) (al : Nat) :
    memsetItem air_fill 1 p k al none = Zig.memset (α := (BitVec 8)) al p k none :=
  (air_fill_stored1 5).memset_undef rfl p k al
attribute [local air_sem ↓] air_fill_memset1 air_fill_memsetTo1 air_fill_memsetUndef1

theorem air_fill_slots : slotsOf air_fill = [] := slotsOf_flat 1 (by decide +kernel)
attribute [local air_sem ↓] air_fill_slots

theorem air_indexOfScalar_name : air_indexOfScalar.name = "slices.indexOfScalar" := rfl
theorem air_indexOfScalar_dialect : air_indexOfScalar.dialect = { version := Air2Lean.ZigVersion.v0_17_1, arch := "x86_64", os := "linux", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["64bit", "adx", "aes", "allow_light_256_bit", "avx", "avx2", "avx512bf16", "avx512bitalg", "avx512bw", "avx512cd", "avx512dq", "avx512f", "avx512ifma", "avx512vbmi", "avx512vbmi2", "avx512vl", "avx512vnni", "avx512vpopcntdq", "bmi", "bmi2", "branchfusion", "clflushopt", "clwb", "clzero", "cmov", "crc32", "cx16", "cx8", "f16c", "fast_15bytenop", "fast_bextr", "fast_dpwssd", "fast_imm16", "fast_lzcnt", "fast_movbe", "fast_scalar_fsqrt", "fast_scalar_shift_masks", "fast_variable_perlane_shuffle", "fast_vector_fsqrt", "fma", "fsgsbase", "fsrm", "fxsr", "gfni", "idivq_to_divl", "invpcid", "lzcnt", "macrofusion", "mmx", "movbe", "mwaitx", "nopl", "pclmul", "pku", "popcnt", "prfchw", "rdpid", "rdpru", "rdrnd", "rdseed", "sahf", "sbb_dep_breaking", "sha", "shstk", "smap", "smep", "sse", "sse2", "sse3", "sse4_1", "sse4_2", "sse4a", "ssse3", "vaes", "vpclmulqdq", "vzeroupper", "wbnoinvd", "x87", "xsave", "xsavec", "xsaveopt", "xsaves"], linkLibc := (some false), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_indexOfScalar_body : air_indexOfScalar.body =
  #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 2, .alloc⟩,
    ⟨2, 3, (.store (.inst 1) (.int 4 (0 : Int)))⟩,
    ⟨23, 3, (.line 2)⟩,
    ⟨3, 3, (.block #[⟨4, 5, (.loop #[⟨5, 4, (.load (.inst 1))⟩,
    ⟨6, 3, (.block #[⟨7, 6, (.bitcast false (.inst 5))⟩,
    ⟨8, 7, (.cmp .lt (.inst 7) (.int 6 (12 : Int)))⟩,
    ⟨9, 5, (.condBr (.inst 8) #[⟨10, 0, (.ptrElemVal (.ptrConst 9 0 0) (.inst 5))⟩,
    ⟨24, 3, (.dbg (some "x") (some (.inst 10)))⟩,
    ⟨25, 3, (.dbg (some "i") (some (.inst 5)))⟩,
    ⟨26, 3, (.line 3)⟩,
    ⟨11, 3, (.block #[⟨12, 7, (.cmp .eq (.inst 10) (.inst 0))⟩,
    ⟨13, 5, (.condBr (.inst 12) #[⟨27, 3, (.line 3)⟩,
    ⟨14, 1, (.wrapOptional (.inst 5))⟩,
    ⟨15, 5, (.ret (.inst 14))⟩] #[⟨16, 5, (.br 11 .void)⟩])⟩])⟩,
    ⟨28, 3, (.line 4)⟩,
    ⟨29, 3, (.dbg none none)⟩,
    ⟨17, 5, (.br 6 .void)⟩] #[⟨18, 5, (.br 3 .void)⟩])⟩])⟩,
    ⟨19, 4, (.arith .add .unchecked (.inst 5) (.int 4 (1 : Int)))⟩,
    ⟨20, 3, (.store (.inst 1) (.inst 19))⟩,
    ⟨21, 5, (.repeat 4)⟩])⟩])⟩,
    ⟨30, 3, (.line 5)⟩,
    ⟨22, 5, (.ret (.optNull 1))⟩] := rfl
theorem air_indexOfScalar_types : air_indexOfScalar.types = #[(.int false 8), (.optional 4), (.ptr "one" false 4), .void, (.int false 64), .noreturn, (.int false 64), .bool, (.ptr "one" true 0), (.ptr "one" true 10), (.array 12 0 true)] := rfl
theorem air_indexOfScalar_layouts : air_indexOfScalar.layouts = #[{ size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 16), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 1), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 1), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 13), align := (some 1), offsets := #[], ptrAlign := none, sentinel := true, sentinelByte := none, sentinelValue := some (.int (0 : Int)), isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_indexOfScalar_params : air_indexOfScalar.params = #[0] := rfl
theorem air_indexOfScalar_abiCalls : air_indexOfScalar.abiCalls = #[] := (rfl)
theorem air_indexOfScalar_ioModel : air_indexOfScalar.ioModel = .std := rfl
theorem air_indexOfScalar_global0 : (air_indexOfScalar.globals[0]?).bind Global.block = some 1 := rfl
attribute [local air_sem] air_indexOfScalar_name air_indexOfScalar_dialect air_indexOfScalar_body air_indexOfScalar_types air_indexOfScalar_layouts air_indexOfScalar_params air_indexOfScalar_abiCalls air_indexOfScalar_ioModel air_indexOfScalar_global0


theorem air_indexOfScalar_slots : slotsOf air_indexOfScalar = [] := slotsOf_flat 7 (by decide +kernel)
theorem air_indexOfScalar_reg1 : regAlloc air_indexOfScalar 1 2 = true := regAlloc_flat 7 (by decide +kernel)
attribute [local air_sem ↓] air_indexOfScalar_slots air_indexOfScalar_reg1
attribute [local air_sem] air_indexOfScalar_reg1

theorem air_lenOr_name : air_lenOr.name = "slices.lenOr" := rfl
theorem air_lenOr_dialect : air_lenOr.dialect = { version := Air2Lean.ZigVersion.v0_17_1, arch := "x86_64", os := "linux", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["64bit", "adx", "aes", "allow_light_256_bit", "avx", "avx2", "avx512bf16", "avx512bitalg", "avx512bw", "avx512cd", "avx512dq", "avx512f", "avx512ifma", "avx512vbmi", "avx512vbmi2", "avx512vl", "avx512vnni", "avx512vpopcntdq", "bmi", "bmi2", "branchfusion", "clflushopt", "clwb", "clzero", "cmov", "crc32", "cx16", "cx8", "f16c", "fast_15bytenop", "fast_bextr", "fast_dpwssd", "fast_imm16", "fast_lzcnt", "fast_movbe", "fast_scalar_fsqrt", "fast_scalar_shift_masks", "fast_variable_perlane_shuffle", "fast_vector_fsqrt", "fma", "fsgsbase", "fsrm", "fxsr", "gfni", "idivq_to_divl", "invpcid", "lzcnt", "macrofusion", "mmx", "movbe", "mwaitx", "nopl", "pclmul", "pku", "popcnt", "prfchw", "rdpid", "rdpru", "rdrnd", "rdseed", "sahf", "sbb_dep_breaking", "sha", "shstk", "smap", "smep", "sse", "sse2", "sse3", "sse4_1", "sse4_2", "sse4a", "ssse3", "vaes", "vpclmulqdq", "vzeroupper", "wbnoinvd", "x87", "xsave", "xsavec", "xsaveopt", "xsaves"], linkLibc := (some false), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_lenOr_body : air_lenOr.body =
  #[⟨0, 0, (.arg 0)⟩,
    ⟨9, 2, (.line 2)⟩,
    ⟨1, 1, (.block #[⟨2, 3, (.isNonNull (.inst 0))⟩,
    ⟨3, 4, (.condBr (.inst 2) #[⟨4, 5, (.optPayload (.inst 0))⟩,
    ⟨10, 2, (.dbg (some "x") (some (.inst 4)))⟩,
    ⟨11, 2, (.line 2)⟩,
    ⟨5, 1, (.sliceLen (.inst 4))⟩,
    ⟨6, 4, (.br 1 (.inst 5))⟩] #[⟨7, 4, (.br 1 (.int 1 (0 : Int)))⟩])⟩])⟩,
    ⟨12, 2, (.line 2)⟩,
    ⟨8, 4, (.ret (.inst 1))⟩] := rfl
theorem air_lenOr_types : air_lenOr.types = #[(.optional 5), (.int false 64), .void, .bool, .noreturn, (.ptr "slice" true 9), (.ptr "one" false 5), (.ptr "one" true 5), (.ptr "one" true 1), (.int false 8)] := rfl
theorem air_lenOr_layouts : air_lenOr.layouts = #[{ size := (some 16), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 16), align := (some 8), offsets := #[], ptrAlign := (some 1), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_lenOr_params : air_lenOr.params = #[0] := rfl
theorem air_lenOr_abiCalls : air_lenOr.abiCalls = #[] := (rfl)
theorem air_lenOr_ioModel : air_lenOr.ioModel = .std := rfl
attribute [local air_sem] air_lenOr_name air_lenOr_dialect air_lenOr_body air_lenOr_types air_lenOr_layouts air_lenOr_params air_lenOr_abiCalls air_lenOr_ioModel

theorem air_lenOr_typed0 (n : Nat) : Typed air_lenOr (n + 2) 0 (Value.ofOpt (fun x => (Value.slice x))) (Value.toOpt (fun x => (Value.toSlice x))) :=
  ((Typed.opt (f := air_lenOr) (n := n + 1) (t := 0) rfl rfl (Typed.slice (f := air_lenOr) (n := n + 0) (t := 5) rfl)) : _)
theorem air_lenOr_ok0 (w : Value) (h : Encodes (Value.ofOpt (fun x => (Value.slice x))) (Value.toOpt (fun x => (Value.toSlice x))) w) : valOkIn air_lenOr (air_lenOr.types.size + 1) 0 w = true :=
  (air_lenOr_typed0 9).ok_of h
attribute [local air_sem ↓] air_lenOr_ok0

theorem air_lenOr_slots : slotsOf air_lenOr = [] := slotsOf_flat 3 (by decide +kernel)
attribute [local air_sem ↓] air_lenOr_slots

theorem air_localArr_name : air_localArr.name = "slices.localArr" := rfl
theorem air_localArr_dialect : air_localArr.dialect = { version := Air2Lean.ZigVersion.v0_17_1, arch := "x86_64", os := "linux", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["64bit", "adx", "aes", "allow_light_256_bit", "avx", "avx2", "avx512bf16", "avx512bitalg", "avx512bw", "avx512cd", "avx512dq", "avx512f", "avx512ifma", "avx512vbmi", "avx512vbmi2", "avx512vl", "avx512vnni", "avx512vpopcntdq", "bmi", "bmi2", "branchfusion", "clflushopt", "clwb", "clzero", "cmov", "crc32", "cx16", "cx8", "f16c", "fast_15bytenop", "fast_bextr", "fast_dpwssd", "fast_imm16", "fast_lzcnt", "fast_movbe", "fast_scalar_fsqrt", "fast_scalar_shift_masks", "fast_variable_perlane_shuffle", "fast_vector_fsqrt", "fma", "fsgsbase", "fsrm", "fxsr", "gfni", "idivq_to_divl", "invpcid", "lzcnt", "macrofusion", "mmx", "movbe", "mwaitx", "nopl", "pclmul", "pku", "popcnt", "prfchw", "rdpid", "rdpru", "rdrnd", "rdseed", "sahf", "sbb_dep_breaking", "sha", "shstk", "smap", "smep", "sse", "sse2", "sse3", "sse4_1", "sse4_2", "sse4a", "ssse3", "vaes", "vpclmulqdq", "vzeroupper", "wbnoinvd", "x87", "xsave", "xsavec", "xsaveopt", "xsaves"], linkLibc := (some false), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_localArr_body : air_localArr.body =
  #[⟨0, 0, (.arg 0)⟩,
    ⟨18, 2, (.line 2)⟩,
    ⟨1, 3, .alloc⟩,
    ⟨2, 2, (.store (.inst 1) (.agg 4 #[(.int 1 (1 : Int)), (.int 1 (2 : Int)), (.int 1 (3 : Int)), (.int 1 (4 : Int))]))⟩,
    ⟨19, 2, (.dbg (some "a") (some (.inst 1)))⟩,
    ⟨20, 2, (.line 3)⟩,
    ⟨3, 0, (.div .rem (.inst 0) (.int 0 (4 : Int)))⟩,
    ⟨21, 2, (.line 3)⟩,
    ⟨4, 5, (.cmp .lt (.inst 3) (.int 0 (4 : Int)))⟩,
    ⟨5, 2, (.block #[⟨6, 6, (.condBr (.inst 4) #[⟨7, 6, (.br 5 .void)⟩] #[⟨8, 6, (.call (.func "debug.FullPanic((function 'defaultPanic')).outOfBounds" true none) #[(.inst 3), (.int 0 (4 : Int))])⟩,
    ⟨9, 6, .unreach⟩])⟩])⟩,
    ⟨10, 8, (.elemPtr (.inst 1) (.inst 3))⟩,
    ⟨11, 1, (.load (.inst 10))⟩,
    ⟨22, 2, (.line 3)⟩,
    ⟨12, 1, (.arith .add .checked (.inst 11) (.int 1 (1 : Int)))⟩,
    ⟨13, 2, (.store (.inst 10) (.inst 12))⟩,
    ⟨23, 2, (.line 4)⟩,
    ⟨14, 1, (.ptrElemVal (.inst 1) (.int 0 (0 : Int)))⟩,
    ⟨24, 2, (.line 4)⟩,
    ⟨15, 1, (.ptrElemVal (.inst 1) (.int 0 (3 : Int)))⟩,
    ⟨25, 2, (.line 4)⟩,
    ⟨16, 1, (.arith .add .checked (.inst 14) (.inst 15))⟩,
    ⟨26, 2, (.line 4)⟩,
    ⟨17, 6, (.ret (.inst 16))⟩] := rfl
theorem air_localArr_types : air_localArr.types = #[(.int false 64), (.int false 8), .void, (.ptr "one" false 4), (.array 4 1 false), .bool, .noreturn, (.other "fn (usize, usize) noreturn"), (.ptr "one" false 1)] := rfl
theorem air_localArr_layouts : air_localArr.layouts = #[{ size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 1), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 1), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_localArr_params : air_localArr.params = #[0] := rfl
theorem air_localArr_abiCalls : air_localArr.abiCalls = #[] := (rfl)
theorem air_localArr_ioModel : air_localArr.ioModel = .std := rfl
attribute [local air_sem] air_localArr_name air_localArr_dialect air_localArr_body air_localArr_types air_localArr_layouts air_localArr_params air_localArr_abiCalls air_localArr_ioModel

theorem air_localArr_dec4 (v : (Vector (BitVec 8) 4)) : (Value.toArr 4 (Value.toBV 8) (Value.ofArr (Value.int false 8) v)) = v :=
  toArr_ofArr (fun _ => by first | rfl | simp only [air_sem]) v
attribute [local air_sem ↓] air_localArr_dec4
theorem air_localArr_typed4 (n : Nat) : Typed air_localArr (n + 2) 4 (Value.ofArr (n := 4) (Value.int false 8)) (Value.toArr 4 (Value.toBV 8)) :=
  ((Typed.array (f := air_localArr) (m := n + 1) (t := 4) rfl rfl (Typed.int (f := air_localArr) (n := n + 0) (t := 1) (s := false) (w := 8) rfl)) : _)
theorem air_localArr_stored4 (n : Nat) :
    Stored air_localArr.noBody (n + 2) 4 (Value.ofArr (n := 4) (Value.int false 8)) (inferInstance : Zig.Enc (Vector (BitVec 8) 4)) :=
  ((Stored.array (f := air_localArr.noBody) (m := n + 1) (t := 4) rfl rfl (Stored.int (f := air_localArr.noBody) (n := n + 0) (t := 1) (s := false) (w := 8) rfl rfl)) : _)
theorem air_localArr_store4 (p : Zig.Ptr) (al : Nat) (w : Value) (h : Encodes (Value.ofArr (n := 4) (Value.int false 8)) (Value.toArr 4 (Value.toBV 8)) w) :
    storeEnc air_localArr (some 4) p al w = Zig.store al p ((Value.toArr 4 (Value.toBV 8)) w) :=
  Stored.storeEnc (air_localArr_stored4 8) (encFor_dict rfl rfl rfl) (air_localArr_typed4 8) p al h
theorem air_localArr_storeUndef4 (p : Zig.Ptr) (al : Nat) : storeUndefEnc air_localArr 4 p al = Zig.storeUndef (Vector (BitVec 8) 4) al p :=
  Stored.storeUndefEnc (air_localArr_stored4 8) (encFor_dict rfl rfl rfl) p al
attribute [local air_sem ↓] air_localArr_store4 air_localArr_storeUndef4

theorem air_localArr_array0 : constAgg air_localArr.noBody (.agg 4 #[(.int 1 (1 : Int)), (.int 1 (2 : Int)), (.int 1 (3 : Int)), (.int 1 (4 : Int))]) =
    pure (Value.ofArr (Value.int false 8) (#v[(1 : BitVec 8), (2 : BitVec 8), (3 : BitVec 8), (4 : BitVec 8)] : Vector (BitVec 8) 4)) := rfl
attribute [local air_sem ↓] air_localArr_array0
attribute [local air_sem high] air_localArr_array0

theorem air_localArr_slots : slotsOf air_localArr = [(1, 4, 1)] := slotsOf_flat 3 (by decide +kernel)
theorem air_localArr_reg1 : regAlloc air_localArr 1 3 = false := regAlloc_flat 3 (by decide +kernel)
theorem air_localArr_copy1 : copyAlloc air_localArr 1 3 = false := copyAlloc_flat 3 (by decide +kernel)
attribute [local air_sem ↓] air_localArr_slots air_localArr_reg1 air_localArr_copy1
attribute [local air_sem] air_localArr_reg1 air_localArr_copy1

theorem air_prevItem_slots : slotsOf air_prevItem = [] := slotsOf_flat 1 (by decide +kernel)
attribute [local air_sem ↓] air_prevItem_slots

theorem air_second_slots : slotsOf air_second = [] := slotsOf_flat 1 (by decide +kernel)
attribute [local air_sem ↓] air_second_slots

/-- struct `slices.Tag`: the aggregate of its fields' values, and the structure of an aggregate. -/
abbrev struct_slices'Tag : Type := Slices.Tag
def struct_slices'Tag.enc (v : struct_slices'Tag) : Value := (.aggCons (Value.ofArr (Value.int false 8) v.name) (.aggCons (Value.int false 8 v.n) .aggNil))
def struct_slices'Tag.dec (v : Value) : struct_slices'Tag := { name := (Value.toArr 4 (Value.toBV 8) v.first), n := (Value.toBV 8 v.rest.first) }
attribute [local air_sem] struct_slices'Tag.enc struct_slices'Tag.dec

theorem air_sentinelArr_name : air_sentinelArr.name = "slices.sentinelArr" := rfl
theorem air_sentinelArr_dialect : air_sentinelArr.dialect = { version := Air2Lean.ZigVersion.v0_17_1, arch := "x86_64", os := "linux", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["64bit", "adx", "aes", "allow_light_256_bit", "avx", "avx2", "avx512bf16", "avx512bitalg", "avx512bw", "avx512cd", "avx512dq", "avx512f", "avx512ifma", "avx512vbmi", "avx512vbmi2", "avx512vl", "avx512vnni", "avx512vpopcntdq", "bmi", "bmi2", "branchfusion", "clflushopt", "clwb", "clzero", "cmov", "crc32", "cx16", "cx8", "f16c", "fast_15bytenop", "fast_bextr", "fast_dpwssd", "fast_imm16", "fast_lzcnt", "fast_movbe", "fast_scalar_fsqrt", "fast_scalar_shift_masks", "fast_variable_perlane_shuffle", "fast_vector_fsqrt", "fma", "fsgsbase", "fsrm", "fxsr", "gfni", "idivq_to_divl", "invpcid", "lzcnt", "macrofusion", "mmx", "movbe", "mwaitx", "nopl", "pclmul", "pku", "popcnt", "prfchw", "rdpid", "rdpru", "rdrnd", "rdseed", "sahf", "sbb_dep_breaking", "sha", "shstk", "smap", "smep", "sse", "sse2", "sse3", "sse4_1", "sse4_2", "sse4a", "ssse3", "vaes", "vpclmulqdq", "vzeroupper", "wbnoinvd", "x87", "xsave", "xsavec", "xsaveopt", "xsaves"], linkLibc := (some false), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_sentinelArr_body : air_sentinelArr.body =
  #[⟨0, 0, (.arg 0)⟩,
    ⟨32, 2, (.line 2)⟩,
    ⟨1, 3, .alloc⟩,
    ⟨2, 4, (.fieldPtr (.inst 1) 0)⟩,
    ⟨3, 5, (.elemPtr (.inst 2) (.int 0 (0 : Int)))⟩,
    ⟨33, 2, (.line 2)⟩,
    ⟨4, 1, (.trunc (.inst 0))⟩,
    ⟨5, 2, (.store (.inst 3) (.inst 4))⟩,
    ⟨6, 5, (.elemPtr (.inst 2) (.int 0 (1 : Int)))⟩,
    ⟨7, 2, (.store (.inst 6) (.int 1 (2 : Int)))⟩,
    ⟨8, 5, (.elemPtr (.inst 2) (.int 0 (2 : Int)))⟩,
    ⟨9, 2, (.store (.inst 8) (.int 1 (3 : Int)))⟩,
    ⟨10, 5, (.elemPtr (.inst 2) (.int 0 (3 : Int)))⟩,
    ⟨11, 2, (.store (.inst 10) (.int 1 (0 : Int)))⟩,
    ⟨12, 5, (.fieldPtr (.inst 1) 1)⟩,
    ⟨13, 2, (.store (.inst 12) (.int 1 (7 : Int)))⟩,
    ⟨34, 2, (.dbg (some "x") (some (.inst 1)))⟩,
    ⟨35, 2, (.line 3)⟩,
    ⟨36, 2, (.dbg (some "p") (some (.inst 1)))⟩,
    ⟨37, 2, (.line 4)⟩,
    ⟨14, 6, (.load (.inst 1))⟩,
    ⟨15, 3, .alloc⟩,
    ⟨16, 2, (.store (.inst 15) (.inst 14))⟩,
    ⟨17, 7, (.bitcast false (.inst 15))⟩,
    ⟨38, 2, (.dbg (some "y") (some (.inst 14)))⟩,
    ⟨39, 2, (.line 5)⟩,
    ⟨40, 2, (.dbg (some "lit") (some (.agg 8 #[(.int 1 (120 : Int)), (.int 1 (121 : Int)), (.int 1 (122 : Int)), (.int 1 (0 : Int))])))⟩,
    ⟨41, 2, (.line 6)⟩,
    ⟨18, 9, (.fieldPtr (.inst 17) 0)⟩,
    ⟨42, 2, (.line 6)⟩,
    ⟨19, 10, (.cmp .le (.inst 0) (.int 0 (3 : Int)))⟩,
    ⟨20, 2, (.block #[⟨21, 11, (.condBr (.inst 19) #[⟨22, 11, (.br 20 .void)⟩] #[⟨23, 11, (.call (.func "debug.FullPanic((function 'defaultPanic')).outOfBounds" true none) #[(.inst 0), (.int 0 (3 : Int))])⟩,
    ⟨24, 11, .unreach⟩])⟩])⟩,
    ⟨25, 1, (.ptrElemVal (.inst 18) (.inst 0))⟩,
    ⟨43, 2, (.line 6)⟩,
    ⟨26, 1, (.arrayElemVal (.agg 8 #[(.int 1 (120 : Int)), (.int 1 (121 : Int)), (.int 1 (122 : Int)), (.int 1 (0 : Int))]) (.inst 0))⟩,
    ⟨27, 1, (.arith .add .wrap (.inst 25) (.inst 26))⟩,
    ⟨44, 2, (.line 6)⟩,
    ⟨28, 13, (.fieldPtr (.inst 17) 1)⟩,
    ⟨29, 1, (.load (.inst 28))⟩,
    ⟨30, 1, (.arith .add .wrap (.inst 27) (.inst 29))⟩,
    ⟨45, 2, (.line 6)⟩,
    ⟨31, 11, (.ret (.inst 30))⟩] := rfl
theorem air_sentinelArr_types : air_sentinelArr.types = #[(.int false 64), (.int false 8), .void, (.ptr "one" false 6), (.ptr "one" false 8), (.ptr "one" false 1), (.struct "slices.Tag" "auto" #[("name", 8), ("n", 1)]), (.ptr "one" true 6), (.array 3 1 true), (.ptr "one" true 8), .bool, .noreturn, (.other "fn (usize, usize) noreturn"), (.ptr "one" true 1)] := rfl
theorem air_sentinelArr_layouts : air_sentinelArr.layouts = #[{ size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 1), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 1), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 1), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 5), align := (some 1), offsets := #[0, 4], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 1), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 1), offsets := #[], ptrAlign := none, sentinel := true, sentinelByte := none, sentinelValue := some (.int (0 : Int)), isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 1), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 1), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_sentinelArr_params : air_sentinelArr.params = #[0] := rfl
theorem air_sentinelArr_abiCalls : air_sentinelArr.abiCalls = #[] := (rfl)
theorem air_sentinelArr_ioModel : air_sentinelArr.ioModel = .std := rfl
attribute [local air_sem] air_sentinelArr_name air_sentinelArr_dialect air_sentinelArr_body air_sentinelArr_types air_sentinelArr_layouts air_sentinelArr_params air_sentinelArr_abiCalls air_sentinelArr_ioModel

theorem air_sentinelArr_typed6 (n : Nat) : Typed air_sentinelArr (n + 3) 6 struct_slices'Tag.enc struct_slices'Tag.dec :=
  ((Typed.struct (f := air_sentinelArr) (n := n + 2) (t := 6) (toFields := (fun v : struct_slices'Tag => (v.name, v.n))) (ofFields := (fun t : (Vector (BitVec 8) 4) × (BitVec 8) => ({ name := t.1, n := t.2 } : struct_slices'Tag))) (fields := #[("name", 8), ("n", 1)]) rfl rfl (fun _ => rfl) (TypedFields.cons (Typed.array (f := air_sentinelArr) (m := n + 1) (t := 8) rfl rfl (Typed.int (f := air_sentinelArr) (n := n + 0) (t := 1) (s := false) (w := 8) rfl)) (TypedFields.last (Typed.int (f := air_sentinelArr) (n := n + 1) (t := 1) (s := false) (w := 8) rfl)))) : _)
theorem air_sentinelArr_stored6 (n : Nat) :
    Stored air_sentinelArr.noBody (n + 3) 6 struct_slices'Tag.enc (inferInstance : Zig.Enc struct_slices'Tag) :=
  ((Stored.struct (f := air_sentinelArr.noBody) (n := n + 2) (t := 6) (toFields := (fun v : struct_slices'Tag => (v.name, v.n))) (ofFields := (fun t : (Vector (BitVec 8) 4) × (BitVec 8) => ({ name := t.1, n := t.2 } : struct_slices'Tag))) (fields := #[("name", 8), ("n", 1)]) (l := { size := (some 5), align := (some 1), offsets := #[0, 4], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }) rfl rfl rfl rfl rfl rfl (fun _ => rfl) (StoredFields.cons (Stored.array (f := air_sentinelArr.noBody) (m := n + 1) (t := 8) rfl rfl (Stored.int (f := air_sentinelArr.noBody) (n := n + 0) (t := 1) (s := false) (w := 8) rfl rfl)) (StoredFields.last (Stored.int (f := air_sentinelArr.noBody) (n := n + 1) (t := 1) (s := false) (w := 8) rfl rfl)))) : _)
theorem air_sentinelArr_load6 (p : Zig.Ptr) (al : Nat) : loadEnc air_sentinelArr 6 p al = (fun v => struct_slices'Tag.enc v) <$> Zig.load struct_slices'Tag al p :=
  Stored.loadEnc (air_sentinelArr_stored6 12) (encFor_dict rfl rfl rfl) p al
theorem air_sentinelArr_store6 (p : Zig.Ptr) (al : Nat) (w : Value) (h : Encodes struct_slices'Tag.enc struct_slices'Tag.dec w) :
    storeEnc air_sentinelArr (some 6) p al w = Zig.store al p (struct_slices'Tag.dec w) :=
  Stored.storeEnc (air_sentinelArr_stored6 12) (encFor_dict rfl rfl rfl) (air_sentinelArr_typed6 12) p al h
theorem air_sentinelArr_storeUndef6 (p : Zig.Ptr) (al : Nat) : storeUndefEnc air_sentinelArr 6 p al = Zig.storeUndef struct_slices'Tag al p :=
  Stored.storeUndefEnc (air_sentinelArr_stored6 12) (encFor_dict rfl rfl rfl) p al
theorem air_sentinelArr_dec8 (v : (Vector (BitVec 8) 4)) : (Value.toArr 4 (Value.toBV 8) (Value.ofArr (Value.int false 8) v)) = v :=
  toArr_ofArr (fun _ => by first | rfl | simp only [air_sem]) v
attribute [local air_sem ↓] air_sentinelArr_dec8
attribute [local air_sem ↓] air_sentinelArr_load6 air_sentinelArr_store6 air_sentinelArr_storeUndef6

theorem air_sentinelArr_array0 : constAgg air_sentinelArr.noBody (.agg 8 #[(.int 1 (120 : Int)), (.int 1 (121 : Int)), (.int 1 (122 : Int)), (.int 1 (0 : Int))]) =
    pure (Value.ofArr (Value.int false 8) (#v[(120 : BitVec 8), (121 : BitVec 8), (122 : BitVec 8), (0 : BitVec 8)] : Vector (BitVec 8) 4)) := rfl
attribute [local air_sem ↓] air_sentinelArr_array0
attribute [local air_sem high] air_sentinelArr_array0

theorem air_sentinelArr_slots : slotsOf air_sentinelArr = [(1, 5, 1), (15, 5, 1)] := slotsOf_flat 3 (by decide +kernel)
theorem air_sentinelArr_reg1 : regAlloc air_sentinelArr 1 3 = false := regAlloc_flat 3 (by decide +kernel)
theorem air_sentinelArr_copy1 : copyAlloc air_sentinelArr 1 3 = false := copyAlloc_flat 3 (by decide +kernel)
theorem air_sentinelArr_reg15 : regAlloc air_sentinelArr 15 3 = false := regAlloc_flat 3 (by decide +kernel)
theorem air_sentinelArr_copy15 : copyAlloc air_sentinelArr 15 3 = false := copyAlloc_flat 3 (by decide +kernel)
attribute [local air_sem ↓] air_sentinelArr_slots air_sentinelArr_reg1 air_sentinelArr_copy1 air_sentinelArr_reg15 air_sentinelArr_copy15
attribute [local air_sem] air_sentinelArr_reg1 air_sentinelArr_copy1 air_sentinelArr_reg15 air_sentinelArr_copy15

theorem air_subZ_slots : slotsOf air_subZ = [] := slotsOf_flat 3 (by decide +kernel)
attribute [local air_sem ↓] air_subZ_slots

theorem air_sumMid_slots : slotsOf air_sumMid = [] := slotsOf_flat 3 (by decide +kernel)
attribute [local air_sem ↓] air_sumMid_slots

theorem air_sumSlice_name : air_sumSlice.name = "slices.sumSlice" := rfl
theorem air_sumSlice_dialect : air_sumSlice.dialect = { version := Air2Lean.ZigVersion.v0_17_1, arch := "x86_64", os := "linux", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["64bit", "adx", "aes", "allow_light_256_bit", "avx", "avx2", "avx512bf16", "avx512bitalg", "avx512bw", "avx512cd", "avx512dq", "avx512f", "avx512ifma", "avx512vbmi", "avx512vbmi2", "avx512vl", "avx512vnni", "avx512vpopcntdq", "bmi", "bmi2", "branchfusion", "clflushopt", "clwb", "clzero", "cmov", "crc32", "cx16", "cx8", "f16c", "fast_15bytenop", "fast_bextr", "fast_dpwssd", "fast_imm16", "fast_lzcnt", "fast_movbe", "fast_scalar_fsqrt", "fast_scalar_shift_masks", "fast_variable_perlane_shuffle", "fast_vector_fsqrt", "fma", "fsgsbase", "fsrm", "fxsr", "gfni", "idivq_to_divl", "invpcid", "lzcnt", "macrofusion", "mmx", "movbe", "mwaitx", "nopl", "pclmul", "pku", "popcnt", "prfchw", "rdpid", "rdpru", "rdrnd", "rdseed", "sahf", "sbb_dep_breaking", "sha", "shstk", "smap", "smep", "sse", "sse2", "sse3", "sse4_1", "sse4_2", "sse4a", "ssse3", "vaes", "vpclmulqdq", "vzeroupper", "wbnoinvd", "x87", "xsave", "xsavec", "xsaveopt", "xsaves"], linkLibc := (some false), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_sumSlice_body : air_sumSlice.body =
  #[⟨0, 0, (.arg 0)⟩,
    ⟨25, 2, (.line 2)⟩,
    ⟨1, 3, .alloc⟩,
    ⟨2, 2, (.store (.inst 1) (.int 1 (0 : Int)))⟩,
    ⟨26, 2, (.dbg (some "t") (some (.inst 1)))⟩,
    ⟨3, 4, .alloc⟩,
    ⟨4, 2, (.store (.inst 3) (.int 5 (0 : Int)))⟩,
    ⟨27, 2, (.line 3)⟩,
    ⟨5, 5, (.sliceLen (.inst 0))⟩,
    ⟨6, 2, (.block #[⟨7, 6, (.loop #[⟨8, 5, (.load (.inst 3))⟩,
    ⟨9, 2, (.block #[⟨10, 7, (.bitcast false (.inst 8))⟩,
    ⟨11, 7, (.bitcast false (.inst 5))⟩,
    ⟨12, 8, (.cmp .lt (.inst 10) (.inst 11))⟩,
    ⟨13, 6, (.condBr (.inst 12) #[⟨14, 1, (.sliceElemVal (.inst 0) (.inst 8))⟩,
    ⟨28, 2, (.dbg (some "x") (some (.inst 14)))⟩,
    ⟨29, 2, (.line 3)⟩,
    ⟨15, 1, (.load (.inst 1))⟩,
    ⟨30, 2, (.line 3)⟩,
    ⟨16, 1, (.arith .add .checked (.inst 15) (.inst 14))⟩,
    ⟨17, 2, (.store (.inst 1) (.inst 16))⟩,
    ⟨31, 2, (.line 3)⟩,
    ⟨32, 2, (.dbg none none)⟩,
    ⟨18, 6, (.br 9 .void)⟩] #[⟨19, 6, (.br 6 .void)⟩])⟩])⟩,
    ⟨20, 5, (.arith .add .unchecked (.inst 8) (.int 5 (1 : Int)))⟩,
    ⟨21, 2, (.store (.inst 3) (.inst 20))⟩,
    ⟨22, 6, (.repeat 7)⟩])⟩])⟩,
    ⟨33, 2, (.line 4)⟩,
    ⟨23, 1, (.load (.inst 1))⟩,
    ⟨34, 2, (.line 4)⟩,
    ⟨24, 6, (.ret (.inst 23))⟩] := rfl
theorem air_sumSlice_types : air_sumSlice.types = #[(.ptr "slice" true 1), (.int false 32), .void, (.ptr "one" false 1), (.ptr "one" false 5), (.int false 64), .noreturn, (.int false 64), .bool] := rfl
theorem air_sumSlice_layouts : air_sumSlice.layouts = #[{ size := (some 16), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_sumSlice_params : air_sumSlice.params = #[0] := rfl
theorem air_sumSlice_abiCalls : air_sumSlice.abiCalls = #[] := (rfl)
theorem air_sumSlice_ioModel : air_sumSlice.ioModel = .std := rfl
attribute [local air_sem] air_sumSlice_name air_sumSlice_dialect air_sumSlice_body air_sumSlice_types air_sumSlice_layouts air_sumSlice_params air_sumSlice_abiCalls air_sumSlice_ioModel


theorem air_sumSlice_slots : slotsOf air_sumSlice = [] := slotsOf_flat 5 (by decide +kernel)
theorem air_sumSlice_reg1 : regAlloc air_sumSlice 1 3 = true := regAlloc_flat 5 (by decide +kernel)
theorem air_sumSlice_reg3 : regAlloc air_sumSlice 3 4 = true := regAlloc_flat 5 (by decide +kernel)
attribute [local air_sem ↓] air_sumSlice_slots air_sumSlice_reg1 air_sumSlice_reg3
attribute [local air_sem] air_sumSlice_reg1 air_sumSlice_reg3

theorem air_sumZ_name : air_sumZ.name = "slices.sumZ" := rfl
theorem air_sumZ_dialect : air_sumZ.dialect = { version := Air2Lean.ZigVersion.v0_17_1, arch := "x86_64", os := "linux", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["64bit", "adx", "aes", "allow_light_256_bit", "avx", "avx2", "avx512bf16", "avx512bitalg", "avx512bw", "avx512cd", "avx512dq", "avx512f", "avx512ifma", "avx512vbmi", "avx512vbmi2", "avx512vl", "avx512vnni", "avx512vpopcntdq", "bmi", "bmi2", "branchfusion", "clflushopt", "clwb", "clzero", "cmov", "crc32", "cx16", "cx8", "f16c", "fast_15bytenop", "fast_bextr", "fast_dpwssd", "fast_imm16", "fast_lzcnt", "fast_movbe", "fast_scalar_fsqrt", "fast_scalar_shift_masks", "fast_variable_perlane_shuffle", "fast_vector_fsqrt", "fma", "fsgsbase", "fsrm", "fxsr", "gfni", "idivq_to_divl", "invpcid", "lzcnt", "macrofusion", "mmx", "movbe", "mwaitx", "nopl", "pclmul", "pku", "popcnt", "prfchw", "rdpid", "rdpru", "rdrnd", "rdseed", "sahf", "sbb_dep_breaking", "sha", "shstk", "smap", "smep", "sse", "sse2", "sse3", "sse4_1", "sse4_2", "sse4a", "ssse3", "vaes", "vpclmulqdq", "vzeroupper", "wbnoinvd", "x87", "xsave", "xsavec", "xsaveopt", "xsaves"], linkLibc := (some false), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_sumZ_body : air_sumZ.body =
  #[⟨0, 0, (.arg 0)⟩,
    ⟨26, 3, (.line 2)⟩,
    ⟨1, 5, .alloc⟩,
    ⟨2, 3, (.store (.inst 1) (.int 1 (0 : Int)))⟩,
    ⟨27, 3, (.dbg (some "sum") (some (.inst 1)))⟩,
    ⟨28, 3, (.line 3)⟩,
    ⟨3, 6, .alloc⟩,
    ⟨4, 3, (.store (.inst 3) (.int 7 (0 : Int)))⟩,
    ⟨29, 3, (.dbg (some "i") (some (.inst 3)))⟩,
    ⟨5, 3, (.block #[⟨6, 8, (.loop #[⟨7, 3, (.block #[⟨30, 3, (.line 4)⟩,
    ⟨8, 7, (.load (.inst 3))⟩,
    ⟨31, 3, (.line 4)⟩,
    ⟨9, 10, (.ptrElemVal (.inst 0) (.inst 8))⟩,
    ⟨10, 11, (.cmp .ne (.inst 9) (.int 10 (0 : Int)))⟩,
    ⟨11, 8, (.condBr (.inst 10) #[⟨32, 3, (.line 4)⟩,
    ⟨12, 1, (.load (.inst 1))⟩,
    ⟨13, 7, (.load (.inst 3))⟩,
    ⟨33, 3, (.line 4)⟩,
    ⟨14, 10, (.ptrElemVal (.inst 0) (.inst 13))⟩,
    ⟨15, 1, (.intCast false (.inst 14))⟩,
    ⟨34, 3, (.line 4)⟩,
    ⟨16, 1, (.arith .add .checked (.inst 12) (.inst 15))⟩,
    ⟨17, 3, (.store (.inst 1) (.inst 16))⟩,
    ⟨35, 3, (.line 4)⟩,
    ⟨36, 3, (.dbg none none)⟩,
    ⟨37, 3, (.line 4)⟩,
    ⟨18, 7, (.load (.inst 3))⟩,
    ⟨38, 3, (.line 4)⟩,
    ⟨19, 7, (.arith .add .checked (.inst 18) (.int 7 (1 : Int)))⟩,
    ⟨20, 3, (.store (.inst 3) (.inst 19))⟩,
    ⟨21, 8, (.br 7 .void)⟩] #[⟨22, 8, (.br 5 .void)⟩])⟩])⟩,
    ⟨23, 8, (.repeat 6)⟩])⟩])⟩,
    ⟨39, 3, (.line 5)⟩,
    ⟨24, 1, (.load (.inst 1))⟩,
    ⟨40, 3, (.line 5)⟩,
    ⟨25, 8, (.ret (.inst 24))⟩] := rfl
theorem air_sumZ_types : air_sumZ.types = #[(.ptr "many" true 10), (.int false 32), (.ptr "one" false 0), .void, (.ptr "one" true 0), (.ptr "one" false 1), (.ptr "one" false 7), (.int false 64), .noreturn, (.ptr "one" true 10), (.int false 8), .bool] := rfl
theorem air_sumZ_layouts : air_sumZ.layouts = #[{ size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 1), sentinel := true, sentinelByte := (some 0), isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 1), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_sumZ_params : air_sumZ.params = #[0] := rfl
theorem air_sumZ_abiCalls : air_sumZ.abiCalls = #[] := (rfl)
theorem air_sumZ_ioModel : air_sumZ.ioModel = .std := rfl
attribute [local air_sem] air_sumZ_name air_sumZ_dialect air_sumZ_body air_sumZ_types air_sumZ_layouts air_sumZ_params air_sumZ_abiCalls air_sumZ_ioModel


theorem air_sumZ_slots : slotsOf air_sumZ = [] := slotsOf_flat 5 (by decide +kernel)
theorem air_sumZ_reg1 : regAlloc air_sumZ 1 5 = true := regAlloc_flat 5 (by decide +kernel)
theorem air_sumZ_reg3 : regAlloc air_sumZ 3 6 = true := regAlloc_flat 5 (by decide +kernel)
attribute [local air_sem ↓] air_sumZ_slots air_sumZ_reg1 air_sumZ_reg3
attribute [local air_sem] air_sumZ_reg1 air_sumZ_reg3

theorem air_total_slots : slotsOf air_total = [] := slotsOf_flat 1 (by decide +kernel)
attribute [local air_sem ↓] air_total_slots

theorem errorName (e : Zig.ErrName) :
    errorNameIn [("Empty", 5), ("TooLong", 6)] e = Value.slice <$> Slices.errorNameOf e := by
  simp only [errorNameIn, Slices.errorNameOf, Cert.map_ite, Cert.map_throw, map_pure]
  rfl
attribute [local air_sem] errorName

theorem plain_0 : plain .std ["slices.sumSlice"] = true := by decide +kernel
theorem callee_0 : panicOf? "debug.FullPanic((function 'defaultPanic')).outOfBounds" = some .outOfBounds := rfl
theorem callee_1 : panicOf? "debug.FullPanic((function 'defaultPanic')).invalidEnumValue" = some .panic := rfl
theorem callee_2 : panicOf? "debug.FullPanic((function 'defaultPanic')).copyLenMismatch" = some .panic := rfl
theorem callee_3 : panicOf? "debug.FullPanic((function 'defaultPanic')).memcpyAlias" = some .panic := rfl
theorem callee_4 : panicOf? "debug.FullPanic((function 'defaultPanic')).startGreaterThanEnd" = some .outOfBounds := rfl
theorem callee_5 : panicOf? "debug.FullPanic((function 'defaultPanic')).sentinelMismatch__anon_1459dd027f9d" = some .panic := rfl
theorem callee_6 : panicOf? "slices.sumSlice" = none := (plain_at plain_0 0 rfl).1
theorem bound_6 : boundStdFn? "slices.sumSlice" .std = none := (plain_at plain_0 0 rfl).2

/-- The certified functions, by fully qualified name. -/
def table : Table := [
  "slices.at",
  "slices.bump",
  "slices.bumpAt",
  "slices.clear",
  "slices.colorName",
  "slices.copy",
  "slices.copyWithin",
  "slices.factorial",
  "slices.failName",
  "slices.fill",
  "slices.indexOfScalar",
  "slices.lenOr",
  "slices.localArr",
  "slices.prevItem",
  "slices.second",
  "slices.sentinelArr",
  "slices.subZ",
  "slices.sumZ"]

def genArms : List (String × (List Value → Zig.MemM Value)) := [
  ("slices.at", fun args =>
    (fun v => (Value.int false 32 v)) <$> Slices.«at» ((args.getD 0 .void).toPtr) ((args.getD 1 .void).toBV 64)),
  ("slices.bump", fun _ =>
    (fun v => (Value.int false 32 v)) <$> Slices.bump ),
  ("slices.bumpAt", fun args =>
    (fun v => (Value.int false 8 v)) <$> Slices.bumpAt ((args.getD 0 .void).toPtr) ((args.getD 1 .void).toBV 64)),
  ("slices.clear", fun args =>
    (fun _ => Value.void) <$> Slices.clear ((args.getD 0 .void).toSlice)),
  ("slices.colorName", fun args =>
    (fun v => (Value.slice v)) <$> Slices.colorName (enum_slices'Color.ofBits ((args.getD 0 .void).toBV 2))),
  ("slices.copy", fun args =>
    (fun _ => Value.void) <$> Slices.copy ((args.getD 0 .void).toSlice) ((args.getD 1 .void).toSlice)),
  ("slices.copyWithin", fun args =>
    (fun _ => Value.void) <$> Slices.copyWithin ((args.getD 0 .void).toSlice) ((args.getD 1 .void).toBV 64) ((args.getD 2 .void).toBV 64) ((args.getD 3 .void).toBV 64)),
  ("slices.factorial", fun args =>
    StateT.lift ((fun v => (Value.int false 16 v)) <$> Slices.factorial ((args.getD 0 .void).toBV 64))),
  ("slices.failName", fun args =>
    (fun v => (Value.slice v)) <$> Slices.failName ((args.getD 0 .void).toBV 8)),
  ("slices.fill", fun args =>
    (fun _ => Value.void) <$> Slices.fill ((args.getD 0 .void).toSlice) ((args.getD 1 .void).toBV 8)),
  ("slices.indexOfScalar", fun args =>
    (fun v => (Value.ofOpt (fun x => (Value.int false 64 x)) v)) <$> Slices.indexOfScalar ((args.getD 0 .void).toBV 8)),
  ("slices.lenOr", fun args =>
    (fun v => (Value.int false 64 v)) <$> Slices.lenOr (Value.toOpt (fun x => (Value.toSlice x)) (args.getD 0 .void))),
  ("slices.localArr", fun args =>
    (fun v => (Value.int false 8 v)) <$> Slices.localArr ((args.getD 0 .void).toBV 64)),
  ("slices.prevItem", fun args =>
    (fun v => (Value.int false 32 v)) <$> Slices.prevItem ((args.getD 0 .void).toPtr)),
  ("slices.second", fun args =>
    (fun v => (Value.int false 32 v)) <$> Slices.second ((args.getD 0 .void).toPtr)),
  ("slices.sentinelArr", fun args =>
    (fun v => (Value.int false 8 v)) <$> Slices.sentinelArr ((args.getD 0 .void).toBV 64)),
  ("slices.subZ", fun args =>
    (fun v => (Value.slice v)) <$> Slices.subZ ((args.getD 0 .void).toSlice) ((args.getD 1 .void).toBV 64) ((args.getD 2 .void).toBV 64)),
  ("slices.sumZ", fun args =>
    (fun v => (Value.int false 32 v)) <$> Slices.sumZ ((args.getD 0 .void).toPtr))]

theorem gen_names : (genArms.map (·.1)).Nodup :=
  names_of (names := ["slices.at", "slices.bump", "slices.bumpAt", "slices.clear", "slices.colorName", "slices.copy", "slices.copyWithin", "slices.factorial", "slices.failName", "slices.fill", "slices.indexOfScalar", "slices.lenOr", "slices.localArr", "slices.prevItem", "slices.second", "slices.sentinelArr", "slices.subZ", "slices.sumZ"]) rfl (by decide +kernel)

/-- The generated definitions as a call oracle (arguments decoded by type). -/
def gen : Oracle := answer (fun _ _ => StateT.lift stuck) genArms

@[local air_sem] theorem gen_at_0 (args : List Value) : gen "slices.at" args =
    (fun v => (Value.int false 32 v)) <$> Slices.«at» ((args.getD 0 .void).toPtr) ((args.getD 1 .void).toBV 64) :=
  answer_at gen_names 0 rfl args
@[local air_sem] theorem gen_at_1 (args : List Value) : gen "slices.bump" args =
    (fun v => (Value.int false 32 v)) <$> Slices.bump  :=
  answer_at gen_names 1 rfl args
@[local air_sem] theorem gen_at_2 (args : List Value) : gen "slices.bumpAt" args =
    (fun v => (Value.int false 8 v)) <$> Slices.bumpAt ((args.getD 0 .void).toPtr) ((args.getD 1 .void).toBV 64) :=
  answer_at gen_names 2 rfl args
@[local air_sem] theorem gen_at_3 (args : List Value) : gen "slices.clear" args =
    (fun _ => Value.void) <$> Slices.clear ((args.getD 0 .void).toSlice) :=
  answer_at gen_names 3 rfl args
@[local air_sem] theorem gen_at_4 (args : List Value) : gen "slices.colorName" args =
    (fun v => (Value.slice v)) <$> Slices.colorName (enum_slices'Color.ofBits ((args.getD 0 .void).toBV 2)) :=
  answer_at gen_names 4 rfl args
@[local air_sem] theorem gen_at_5 (args : List Value) : gen "slices.copy" args =
    (fun _ => Value.void) <$> Slices.copy ((args.getD 0 .void).toSlice) ((args.getD 1 .void).toSlice) :=
  answer_at gen_names 5 rfl args
@[local air_sem] theorem gen_at_6 (args : List Value) : gen "slices.copyWithin" args =
    (fun _ => Value.void) <$> Slices.copyWithin ((args.getD 0 .void).toSlice) ((args.getD 1 .void).toBV 64) ((args.getD 2 .void).toBV 64) ((args.getD 3 .void).toBV 64) :=
  answer_at gen_names 6 rfl args
@[local air_sem] theorem gen_at_7 (args : List Value) : gen "slices.factorial" args =
    StateT.lift ((fun v => (Value.int false 16 v)) <$> Slices.factorial ((args.getD 0 .void).toBV 64)) :=
  answer_at gen_names 7 rfl args
@[local air_sem] theorem gen_at_8 (args : List Value) : gen "slices.failName" args =
    (fun v => (Value.slice v)) <$> Slices.failName ((args.getD 0 .void).toBV 8) :=
  answer_at gen_names 8 rfl args
@[local air_sem] theorem gen_at_9 (args : List Value) : gen "slices.fill" args =
    (fun _ => Value.void) <$> Slices.fill ((args.getD 0 .void).toSlice) ((args.getD 1 .void).toBV 8) :=
  answer_at gen_names 9 rfl args
@[local air_sem] theorem gen_at_10 (args : List Value) : gen "slices.indexOfScalar" args =
    (fun v => (Value.ofOpt (fun x => (Value.int false 64 x)) v)) <$> Slices.indexOfScalar ((args.getD 0 .void).toBV 8) :=
  answer_at gen_names 10 rfl args
@[local air_sem] theorem gen_at_11 (args : List Value) : gen "slices.lenOr" args =
    (fun v => (Value.int false 64 v)) <$> Slices.lenOr (Value.toOpt (fun x => (Value.toSlice x)) (args.getD 0 .void)) :=
  answer_at gen_names 11 rfl args
@[local air_sem] theorem gen_at_12 (args : List Value) : gen "slices.localArr" args =
    (fun v => (Value.int false 8 v)) <$> Slices.localArr ((args.getD 0 .void).toBV 64) :=
  answer_at gen_names 12 rfl args
@[local air_sem] theorem gen_at_13 (args : List Value) : gen "slices.prevItem" args =
    (fun v => (Value.int false 32 v)) <$> Slices.prevItem ((args.getD 0 .void).toPtr) :=
  answer_at gen_names 13 rfl args
@[local air_sem] theorem gen_at_14 (args : List Value) : gen "slices.second" args =
    (fun v => (Value.int false 32 v)) <$> Slices.second ((args.getD 0 .void).toPtr) :=
  answer_at gen_names 14 rfl args
@[local air_sem] theorem gen_at_15 (args : List Value) : gen "slices.sentinelArr" args =
    (fun v => (Value.int false 8 v)) <$> Slices.sentinelArr ((args.getD 0 .void).toBV 64) :=
  answer_at gen_names 15 rfl args
@[local air_sem] theorem gen_at_16 (args : List Value) : gen "slices.subZ" args =
    (fun v => (Value.slice v)) <$> Slices.subZ ((args.getD 0 .void).toSlice) ((args.getD 1 .void).toBV 64) ((args.getD 2 .void).toBV 64) :=
  answer_at gen_names 16 rfl args
@[local air_sem] theorem gen_at_17 (args : List Value) : gen "slices.sumZ" args =
    (fun v => (Value.int false 32 v)) <$> Slices.sumZ ((args.getD 0 .void).toPtr) :=
  answer_at gen_names 17 rfl args

/-- `slices.at`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem at_step (call : Oracle) (p0 : Zig.Ptr) (p1 : BitVec 64) (m : Zig.Mem) :
    (execFunc program call air_at [(Value.ptr p0), (Value.int false 64 p1)]).run m =
      (fun r => ((Value.int false 32 r.1), r.2)) <$> (Slices.«at» p0 p1).run m := by
  conv => rhs; rw [Slices.«at»]
  simp (maxSteps := 2000000) only [air_at, air_sem, policy_at, entry_at, frame_at, source_0]

theorem at_fix (args : List Value)
    (h : argsOk air_at air_at.params.toList args = true) :
    execFunc program gen air_at args = gen "slices.at" args := by
  replace h : argsOk air_at [0, 1] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain ⟨v1, args, rfl, h1, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOk (.ptr "many" true 2) v0 = true := h0
  rw [valOk_ptr (hs := by decide) h0]
  replace h1 : valOk (.int false 64) v1 = true := h1
  rw [valOk_int h1]
  refine StateT.ext fun m => ?_
  rw [at_step gen v0.toPtr (v1.toBV 64)]
  simp only [air_sem]

/-- `slices.bump`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem bump_step (call : Oracle)  (m : Zig.Mem) :
    (execFunc program call air_bump []).run m =
      (fun r => ((Value.int false 32 r.1), r.2)) <$> (Slices.bump ).run m := by
  conv => rhs; rw [Slices.bump]
  simp (maxSteps := 2000000) only [air_bump, air_sem, policy_bump, entry_bump, frame_bump, source_1]

theorem bump_fix (args : List Value)
    (h : argsOk air_bump air_bump.params.toList args = true) :
    execFunc program gen air_bump args = gen "slices.bump" args := by
  replace h : argsOk air_bump [] args = true := h
  obtain rfl := argsOk_nil h
  refine StateT.ext fun m => ?_
  rw [bump_step gen ]
  simp only [air_sem]

set_option maxHeartbeats 600000 in
/-- `slices.bumpAt`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem bumpAt_step (call : Oracle) (p0 : Zig.Ptr) (p1 : BitVec 64) (m : Zig.Mem) :
    (execFunc program call air_bumpAt [(Value.ptr p0), (Value.int false 64 p1)]).run m =
      (fun r => ((Value.int false 8 r.1), r.2)) <$> (Slices.bumpAt p0 p1).run m := by
  conv => rhs; rw [Slices.bumpAt]
  simp (maxSteps := 2000000) only [air_bumpAt, air_sem, policy_bumpAt, entry_bumpAt, frame_bumpAt, source_2, callee_0]

theorem bumpAt_fix (args : List Value)
    (h : argsOk air_bumpAt air_bumpAt.params.toList args = true) :
    execFunc program gen air_bumpAt args = gen "slices.bumpAt" args := by
  replace h : argsOk air_bumpAt [0, 1] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain ⟨v1, args, rfl, h1, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOk (.ptr "one" false 10) v0 = true := h0
  rw [valOk_ptr (hs := by decide) h0]
  replace h1 : valOk (.int false 64) v1 = true := h1
  rw [valOk_int h1]
  refine StateT.ext fun m => ?_
  rw [bumpAt_step gen v0.toPtr (v1.toBV 64)]
  simp only [air_sem]

/-- `slices.clear`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem clear_step (call : Oracle) (p0 : Zig.Slice) (m : Zig.Mem) :
    (execFunc program call air_clear [(Value.slice p0)]).run m =
      (fun r => (Value.void, r.2)) <$> (Slices.clear p0).run m := by
  conv => rhs; rw [Slices.clear]
  simp (maxSteps := 2000000) only [air_sem, policy_clear, entry_clear, frame_clear, source_3]

theorem clear_fix (args : List Value)
    (h : argsOk air_clear air_clear.params.toList args = true) :
    execFunc program gen air_clear args = gen "slices.clear" args := by
  replace h : argsOk air_clear [0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOk (.ptr "slice" false 3) v0 = true := h0
  rw [valOk_slice h0]
  refine StateT.ext fun m => ?_
  rw [clear_step gen v0.toSlice]
  simp only [air_sem]

set_option maxHeartbeats 400000 in
/-- `slices.colorName`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem colorName_step (call : Oracle) (p0 : enum_slices'Color) (m : Zig.Mem) :
    (execFunc program call air_colorName [(Value.int false 2 (enum_slices'Color.bits p0))]).run m =
      (fun r => ((Value.slice r.1), r.2)) <$> (Slices.colorName p0).run m := by
  conv => rhs; rw [Slices.colorName]
  simp (maxSteps := 2000000) only [air_colorName, air_sem, policy_colorName, entry_colorName, frame_colorName, source_4, callee_1]

theorem colorName_fix (args : List Value)
    (h : argsOk air_colorName air_colorName.params.toList args = true) :
    execFunc program gen air_colorName args = gen "slices.colorName" args := by
  replace h : argsOk air_colorName [0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : (valOk (.int false 2) v0 && valOk (.enum "slices.Color" 7 true #[("red", (0 : Int)), ("green", (1 : Int)), ("blue", (2 : Int))]) v0) = true := h0
  rw [enum_slices'Color.inv h0]
  refine StateT.ext fun m => ?_
  rw [colorName_step gen (enum_slices'Color.ofBits (v0.toBV 2))]
  simp only [air_sem]

set_option maxHeartbeats 800000 in
/-- `slices.copy`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem copy_step (call : Oracle) (p0 : Zig.Slice) (p1 : Zig.Slice) (m : Zig.Mem) :
    (execFunc program call air_copy [(Value.slice p0), (Value.slice p1)]).run m =
      (fun r => (Value.void, r.2)) <$> (Slices.copy p0 p1).run m := by
  conv => rhs; rw [Slices.copy]
  simp (maxSteps := 2000000) only [air_copy, air_sem, policy_copy, entry_copy, frame_copy, source_5, callee_2, callee_3]
  all_goals repeat (first
    | with_reducible rfl
    | (rw [checkSliceEnd_of ?bound]; (case bound => simp (config := { failIfUnchanged := false }) only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega); simp only [StateT.run_pure, pure_bind])
    | (rw [checkCopyLen_of ?bound]; (case bound => simp (config := { failIfUnchanged := false }) only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega); simp only [StateT.run_pure, pure_bind])
    | (refine (memcpy_count (by omega) ..).trans ?_)
    | (refine bind_congr_result fun _ h => ?_; first | (with_reducible replace h := add_ok h; simp (config := { failIfUnchanged := false }) only [le_toNat, lt_toNat, eq_toNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h) | (with_reducible replace h := sub_ok h; simp (config := { failIfUnchanged := false }) only [le_toNat, lt_toNat, eq_toNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h))
    | (refine ite_congr rfl (fun h => ?_) fun h => ?_ <;> simp (config := { failIfUnchanged := false }) only [le_toNat, lt_toNat, eq_toNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h)
    | (refine bind_congr fun _ => ?_)
    | (refine ite_congr rfl (fun _ => ?_) fun _ => ?_)
    | rfl)

theorem copy_fix (args : List Value)
    (h : argsOk air_copy air_copy.params.toList args = true) :
    execFunc program gen air_copy args = gen "slices.copy" args := by
  replace h : argsOk air_copy [0, 1] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain ⟨v1, args, rfl, h1, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOk (.ptr "slice" false 9) v0 = true := h0
  rw [valOk_slice h0]
  replace h1 : valOk (.ptr "slice" true 9) v1 = true := h1
  rw [valOk_slice h1]
  refine StateT.ext fun m => ?_
  rw [copy_step gen v0.toSlice v1.toSlice]
  simp only [air_sem]

set_option maxHeartbeats 1200000 in
/-- `slices.copyWithin`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem copyWithin_step (call : Oracle) (p0 : Zig.Slice) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (m : Zig.Mem) :
    (execFunc program call air_copyWithin [(Value.slice p0), (Value.int false 64 p1), (Value.int false 64 p2), (Value.int false 64 p3)]).run m =
      (fun r => (Value.void, r.2)) <$> (Slices.copyWithin p0 p1 p2 p3).run m := by
  conv => rhs; rw [Slices.copyWithin]
  simp (maxSteps := 2000000) only [air_copyWithin, air_sem, policy_copyWithin, entry_copyWithin, frame_copyWithin, source_6, callee_0, callee_2]
  all_goals repeat (first
    | with_reducible rfl
    | (rw [checkSliceEnd_of ?bound]; (case bound => simp (config := { failIfUnchanged := false }) only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega); simp only [StateT.run_pure, pure_bind])
    | (rw [checkCopyLen_of ?bound]; (case bound => simp (config := { failIfUnchanged := false }) only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega); simp only [StateT.run_pure, pure_bind])
    | (refine (memcpy_count (by omega) ..).trans ?_)
    | (refine bind_congr_result fun _ h => ?_; first | (with_reducible replace h := add_ok h; simp (config := { failIfUnchanged := false }) only [le_toNat, lt_toNat, eq_toNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h) | (with_reducible replace h := sub_ok h; simp (config := { failIfUnchanged := false }) only [le_toNat, lt_toNat, eq_toNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h))
    | (refine ite_congr rfl (fun h => ?_) fun h => ?_ <;> simp (config := { failIfUnchanged := false }) only [le_toNat, lt_toNat, eq_toNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h)
    | (refine bind_congr fun _ => ?_)
    | (refine ite_congr rfl (fun _ => ?_) fun _ => ?_)
    | rfl)

theorem copyWithin_fix (args : List Value)
    (h : argsOk air_copyWithin air_copyWithin.params.toList args = true) :
    execFunc program gen air_copyWithin args = gen "slices.copyWithin" args := by
  replace h : argsOk air_copyWithin [0, 1, 1, 1] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain ⟨v1, args, rfl, h1, h⟩ := argsOk_cons h
  obtain ⟨v2, args, rfl, h2, h⟩ := argsOk_cons h
  obtain ⟨v3, args, rfl, h3, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOk (.ptr "slice" false 10) v0 = true := h0
  rw [valOk_slice h0]
  replace h1 : valOk (.int false 64) v1 = true := h1
  rw [valOk_int h1]
  replace h2 : valOk (.int false 64) v2 = true := h2
  rw [valOk_int h2]
  replace h3 : valOk (.int false 64) v3 = true := h3
  rw [valOk_int h3]
  refine StateT.ext fun m => ?_
  rw [copyWithin_step gen v0.toSlice (v1.toBV 64) (v2.toBV 64) (v3.toBV 64)]
  simp only [air_sem]

set_option maxHeartbeats 400000 in
/-- `slices.factorial`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem factorial_step (call : Oracle) (p0 : BitVec 64) (m : Zig.Mem) :
    (execFunc program call air_factorial [(Value.int false 64 p0)]).run m =
      (fun v => ((Value.int false 16 v), m)) <$> Slices.factorial p0 := by
  conv => rhs; rw [Slices.factorial]
  simp (maxSteps := 2000000) only [air_sem, policy_factorial, entry_factorial, frame_factorial, source_7, callee_0]

theorem factorial_fix (args : List Value)
    (h : argsOk air_factorial air_factorial.params.toList args = true) :
    execFunc program gen air_factorial args = gen "slices.factorial" args := by
  replace h : argsOk air_factorial [0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOk (.int false 64) v0 = true := h0
  rw [valOk_int h0]
  refine StateT.ext fun m => ?_
  rw [factorial_step gen (v0.toBV 64)]
  simp only [air_sem]

set_option maxHeartbeats 400000 in
/-- `slices.failName`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem failName_step (call : Oracle) (p0 : BitVec 8) (m : Zig.Mem) :
    (execFunc program call air_failName [(Value.int false 8 p0)]).run m =
      (fun r => ((Value.slice r.1), r.2)) <$> (Slices.failName p0).run m := by
  conv => rhs; rw [Slices.failName]
  simp (maxSteps := 2000000) only [air_failName, air_sem, policy_failName, entry_failName, frame_failName, source_8]

theorem failName_fix (args : List Value)
    (h : argsOk air_failName air_failName.params.toList args = true) :
    execFunc program gen air_failName args = gen "slices.failName" args := by
  replace h : argsOk air_failName [0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOk (.int false 8) v0 = true := h0
  rw [valOk_int h0]
  refine StateT.ext fun m => ?_
  rw [failName_step gen (v0.toBV 8)]
  simp only [air_sem]

/-- `slices.fill`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem fill_step (call : Oracle) (p0 : Zig.Slice) (p1 : BitVec 8) (m : Zig.Mem) :
    (execFunc program call air_fill [(Value.slice p0), (Value.int false 8 p1)]).run m =
      (fun r => (Value.void, r.2)) <$> (Slices.fill p0 p1).run m := by
  conv => rhs; rw [Slices.fill]
  simp (maxSteps := 2000000) only [air_sem, policy_fill, entry_fill, frame_fill, source_9]

theorem fill_fix (args : List Value)
    (h : argsOk air_fill air_fill.params.toList args = true) :
    execFunc program gen air_fill args = gen "slices.fill" args := by
  replace h : argsOk air_fill [0, 1] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain ⟨v1, args, rfl, h1, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOk (.ptr "slice" false 1) v0 = true := h0
  rw [valOk_slice h0]
  replace h1 : valOk (.int false 8) v1 = true := h1
  rw [valOk_int h1]
  refine StateT.ext fun m => ?_
  rw [fill_step gen v0.toSlice (v1.toBV 8)]
  simp only [air_sem]


/-- The generated exits of `slices.indexOfScalar` as AIR exits. -/
def enc_indexOfScalar : Slices.indexOfScalarExit → Exit
  | .ret v => .ret (Value.ofOpt (fun x => (Value.int false 64 x)) v)
  | .br11 => .br 11 .void
  | .br6 => .br 6 .void
  | .br3 => .br 3 .void
  | .rep4 => .rep 4

set_option maxHeartbeats 800000 in
theorem indexOfScalar_loop4_body (call : Oracle) (args : List Value) (slots : List (InstId × Zig.Ptr)) (env : Env) (st : Frame) (x0 : BitVec 8)
    (h0 : env 0 = some (0, (Value.int false 8 x0))) (h1 : env 1 = some (2, .cell 1 2 [])) (s : Slices.indexOfScalarLocals) (m : Zig.Mem) :
    ((execIteration ⟨program, air_indexOfScalar, args, call, (fun _ => none), slots⟩ (Array.toList #[⟨5, 4, (.load (.inst 1))⟩,
    ⟨6, 3, (.block #[⟨7, 6, (.bitcast false (.inst 5))⟩,
    ⟨8, 7, (.cmp .lt (.inst 7) (.int 6 (12 : Int)))⟩,
    ⟨9, 5, (.condBr (.inst 8) #[⟨10, 0, (.ptrElemVal (.ptrConst 9 0 0) (.inst 5))⟩,
    ⟨24, 3, (.dbg (some "x") (some (.inst 10)))⟩,
    ⟨25, 3, (.dbg (some "i") (some (.inst 5)))⟩,
    ⟨26, 3, (.line 3)⟩,
    ⟨11, 3, (.block #[⟨12, 7, (.cmp .eq (.inst 10) (.inst 0))⟩,
    ⟨13, 5, (.condBr (.inst 12) #[⟨27, 3, (.line 3)⟩,
    ⟨14, 1, (.wrapOptional (.inst 5))⟩,
    ⟨15, 5, (.ret (.inst 14))⟩] #[⟨16, 5, (.br 11 .void)⟩])⟩])⟩,
    ⟨28, 3, (.line 4)⟩,
    ⟨29, 3, (.dbg none none)⟩,
    ⟨17, 5, (.br 6 .void)⟩] #[⟨18, 5, (.br 3 .void)⟩])⟩])⟩,
    ⟨19, 4, (.arith .add .unchecked (.inst 5) (.int 4 (1 : Int)))⟩,
    ⟨20, 3, (.store (.inst 1) (.inst 19))⟩,
    ⟨21, 5, (.repeat 4)⟩]) env).run (Frame.setCell st 1 (some (Value.int false 64 s.local1)))).run m =
      ((fun r => (enc_indexOfScalar r.1, (Frame.setCell st 1 (some (Value.int false 64 r.2.local1))))) <$> (Slices.indexOfScalar.loop4 x0).run s).run m := by
  conv => rhs; rw [Slices.indexOfScalar.loop4]
  simp (maxSteps := 2000000) only [air_indexOfScalar_name, air_indexOfScalar_dialect, air_indexOfScalar_body, air_indexOfScalar_types, air_indexOfScalar_layouts, air_indexOfScalar_params, air_indexOfScalar_abiCalls, air_indexOfScalar_ioModel, air_indexOfScalar_global0, air_sem, enc_indexOfScalar, policy_indexOfScalar, entry_indexOfScalar, frame_indexOfScalar, source_10, h0, h1, Env.val, Frame.cell]
  all_goals repeat (first
    | with_reducible rfl
    | (refine bind_congr fun _ => ?_)
    | (refine ite_congr rfl (fun _ => ?_) fun _ => ?_)
    | rfl)

theorem indexOfScalar_loop4_comm (call : Oracle) (args : List Value) (slots : List (InstId × Zig.Ptr)) (env : Env) (st : Frame) (x0 : BitVec 8)
    (h0 : env 0 = some (0, (Value.int false 8 x0))) (h1 : env 1 = some (2, .cell 1 2 [])) (s : Slices.indexOfScalarLocals) :
    (execLoop ⟨program, air_indexOfScalar, args, call, (fun _ => none), slots⟩ 4 #[⟨5, 4, (.load (.inst 1))⟩,
    ⟨6, 3, (.block #[⟨7, 6, (.bitcast false (.inst 5))⟩,
    ⟨8, 7, (.cmp .lt (.inst 7) (.int 6 (12 : Int)))⟩,
    ⟨9, 5, (.condBr (.inst 8) #[⟨10, 0, (.ptrElemVal (.ptrConst 9 0 0) (.inst 5))⟩,
    ⟨24, 3, (.dbg (some "x") (some (.inst 10)))⟩,
    ⟨25, 3, (.dbg (some "i") (some (.inst 5)))⟩,
    ⟨26, 3, (.line 3)⟩,
    ⟨11, 3, (.block #[⟨12, 7, (.cmp .eq (.inst 10) (.inst 0))⟩,
    ⟨13, 5, (.condBr (.inst 12) #[⟨27, 3, (.line 3)⟩,
    ⟨14, 1, (.wrapOptional (.inst 5))⟩,
    ⟨15, 5, (.ret (.inst 14))⟩] #[⟨16, 5, (.br 11 .void)⟩])⟩])⟩,
    ⟨28, 3, (.line 4)⟩,
    ⟨29, 3, (.dbg none none)⟩,
    ⟨17, 5, (.br 6 .void)⟩] #[⟨18, 5, (.br 3 .void)⟩])⟩])⟩,
    ⟨19, 4, (.arith .add .unchecked (.inst 5) (.int 4 (1 : Int)))⟩,
    ⟨20, 3, (.store (.inst 1) (.inst 19))⟩,
    ⟨21, 5, (.repeat 4)⟩] env).run (Frame.setCell st 1 (some (Value.int false 64 s.local1))) =
      mapRes enc_indexOfScalar (fun s : Slices.indexOfScalarLocals => (Frame.setCell st 1 (some (Value.int false 64 s.local1)))) <$> (Zig.loop (Slices.indexOfScalar.loop4 x0) Slices.indexOfScalar.again4).run s := by
  unfold execLoop
  exact loop_comm _ _ (Exit.again 4) Slices.indexOfScalar.again4 enc_indexOfScalar (fun s : Slices.indexOfScalarLocals => (Frame.setCell st 1 (some (Value.int false 64 s.local1))))
    (fun s => StateT.ext fun m => indexOfScalar_loop4_body call args slots env st x0 h0 h1 s m)
    (by intro e; cases e <;> rfl) s

theorem indexOfScalar_loop4_exits (x0 : BitVec 8) (s : Slices.indexOfScalarLocals) (m : Zig.Mem) (r : (Slices.indexOfScalarExit × Slices.indexOfScalarLocals) × Zig.Mem)
    (hr : (((Zig.loop (Slices.indexOfScalar.loop4 x0) Slices.indexOfScalar.again4).run s).run m).run = some (.ok r)) :
    Exit.again 4 (enc_indexOfScalar r.1.1) = false ∧ exitOk [3] [] (enc_indexOfScalar r.1.1) = true := by
  let env : Env := (Env.set (Env.set (fun _ => none) 0 0 (Value.int false 8 x0)) 1 2 (.cell 1 2 []))
  exact ok_transfer (F := fun s : Slices.indexOfScalarLocals => (Frame.setCell ({} : Frame) 1 (some (Value.int false 64 s.local1))))
    (indexOfScalar_loop4_comm (fun _ _ => StateT.lift stuck) [] [] env {} x0 (by simp [env, Env.set]) (by simp [env, Env.set]) s)
    (execLoop_ok _ 4 _ env [3] [] (by simp [wfBody, wfInst, wfCases])) m r hr

theorem indexOfScalar_loop4 (call : Oracle) (args : List Value) (slots : List (InstId × Zig.Ptr)) (env : Env) (st : Frame) (B : Array Inst)
    (hB : B = #[⟨5, 4, (.load (.inst 1))⟩,
    ⟨6, 3, (.block #[⟨7, 6, (.bitcast false (.inst 5))⟩,
    ⟨8, 7, (.cmp .lt (.inst 7) (.int 6 (12 : Int)))⟩,
    ⟨9, 5, (.condBr (.inst 8) #[⟨10, 0, (.ptrElemVal (.ptrConst 9 0 0) (.inst 5))⟩,
    ⟨24, 3, (.dbg (some "x") (some (.inst 10)))⟩,
    ⟨25, 3, (.dbg (some "i") (some (.inst 5)))⟩,
    ⟨26, 3, (.line 3)⟩,
    ⟨11, 3, (.block #[⟨12, 7, (.cmp .eq (.inst 10) (.inst 0))⟩,
    ⟨13, 5, (.condBr (.inst 12) #[⟨27, 3, (.line 3)⟩,
    ⟨14, 1, (.wrapOptional (.inst 5))⟩,
    ⟨15, 5, (.ret (.inst 14))⟩] #[⟨16, 5, (.br 11 .void)⟩])⟩])⟩,
    ⟨28, 3, (.line 4)⟩,
    ⟨29, 3, (.dbg none none)⟩,
    ⟨17, 5, (.br 6 .void)⟩] #[⟨18, 5, (.br 3 .void)⟩])⟩])⟩,
    ⟨19, 4, (.arith .add .unchecked (.inst 5) (.int 4 (1 : Int)))⟩,
    ⟨20, 3, (.store (.inst 1) (.inst 19))⟩,
    ⟨21, 5, (.repeat 4)⟩])
    (h0 : env 0 = some (0, (Value.int false 8 (Value.toBV 8 (env.val 0))))) (h1 : env 1 = some (2, .cell 1 2 []))
    (hc1 : st.cells 1 = some (Value.int false 64 (Value.toBV 64 (st.cell 1)))) :
    (execLoop ⟨program, air_indexOfScalar, args, call, (fun _ => none), slots⟩ 4 B env).run st =
      mapRes enc_indexOfScalar (fun s : Slices.indexOfScalarLocals => (Frame.setCell st 1 (some (Value.int false 64 s.local1)))) <$>
        (Zig.loop (Slices.indexOfScalar.loop4 (Value.toBV 8 (env.val 0))) Slices.indexOfScalar.again4).run { (default : Slices.indexOfScalarLocals) with local1 := (Value.toBV 64 (st.cell 1)) } := by
  subst hB
  have e : (Frame.setCell st 1 (some (Value.int false 64 { (default : Slices.indexOfScalarLocals) with local1 := (Value.toBV 64 (st.cell 1)) }.local1))) = st := by
    dsimp only
    rw [Frame.setCell_eq _ _ _ hc1]
  conv => lhs; rw [← e]
  exact indexOfScalar_loop4_comm call args slots env st (Value.toBV 8 (env.val 0)) h0 h1 { (default : Slices.indexOfScalarLocals) with local1 := (Value.toBV 64 (st.cell 1)) }

set_option maxHeartbeats 800000 in
/-- `slices.indexOfScalar`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem indexOfScalar_step (call : Oracle) (p0 : BitVec 8) (m : Zig.Mem) :
    (execFunc program call air_indexOfScalar [(Value.int false 8 p0)]).run m =
      (fun r => ((Value.ofOpt (fun x => (Value.int false 64 x)) r.1), r.2)) <$> (Slices.indexOfScalar p0).run m := by
  conv => rhs; rw [Slices.indexOfScalar]
  simp (maxSteps := 2000000) only [air_indexOfScalar_name, air_indexOfScalar_dialect, air_indexOfScalar_body, air_indexOfScalar_types, air_indexOfScalar_layouts, air_indexOfScalar_params, air_indexOfScalar_abiCalls, air_indexOfScalar_ioModel, air_indexOfScalar_global0, air_sem, enc_indexOfScalar, policy_indexOfScalar, entry_indexOfScalar, frame_indexOfScalar, source_10, indexOfScalar_loop4, Env.val, Frame.cell]
  all_goals repeat (first
    | with_reducible rfl
    | (refine bind_congr_ok _ _ (fun r hr => indexOfScalar_loop4_exits _ _ _ r hr) ?_
       rintro ⟨⟨e, s⟩, m⟩ ⟨ha, hk⟩
       cases e <;> simp (config := { failIfUnchanged := false }) (maxSteps := 2000000) only [air_indexOfScalar_name, air_indexOfScalar_dialect, air_indexOfScalar_body, air_indexOfScalar_types, air_indexOfScalar_layouts, air_indexOfScalar_params, air_indexOfScalar_abiCalls, air_indexOfScalar_ioModel, air_indexOfScalar_global0, air_sem, enc_indexOfScalar, policy_indexOfScalar, entry_indexOfScalar, frame_indexOfScalar, source_10, indexOfScalar_loop4, Env.val, Frame.cell, Exit.again, exitOk] at ha hk ⊢)
    | (refine bind_congr fun _ => ?_)
    | (refine ite_congr rfl (fun _ => ?_) fun _ => ?_)
    | rfl)

theorem indexOfScalar_fix (args : List Value)
    (h : argsOk air_indexOfScalar air_indexOfScalar.params.toList args = true) :
    execFunc program gen air_indexOfScalar args = gen "slices.indexOfScalar" args := by
  replace h : argsOk air_indexOfScalar [0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOk (.int false 8) v0 = true := h0
  rw [valOk_int h0]
  refine StateT.ext fun m => ?_
  rw [indexOfScalar_step gen (v0.toBV 8)]
  simp only [air_sem]

set_option maxHeartbeats 400000 in
/-- `slices.lenOr`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem lenOr_step (call : Oracle) (p0 : Option (Zig.Slice)) (m : Zig.Mem) :
    (execFunc program call air_lenOr [(Value.ofOpt (fun x => (Value.slice x)) p0)]).run m =
      (fun r => ((Value.int false 64 r.1), r.2)) <$> (Slices.lenOr p0).run m := by
  conv => rhs; rw [Slices.lenOr]
  simp (maxSteps := 2000000) only [air_sem, policy_lenOr, entry_lenOr, frame_lenOr, source_11]

theorem lenOr_fix (args : List Value)
    (h : argsOk air_lenOr air_lenOr.params.toList args = true) :
    execFunc program gen air_lenOr args = gen "slices.lenOr" args := by
  replace h : argsOk air_lenOr [0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOkIn air_lenOr (air_lenOr.types.size + 1) 0 v0 = true := h0
  rw [(air_lenOr_typed0 9).inv _ h0]
  refine StateT.ext fun m => ?_
  rw [lenOr_step gen (Value.toOpt (fun x => (Value.toSlice x)) v0)]
  simp only [air_sem]

set_option maxHeartbeats 800000 in
/-- `slices.localArr`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem localArr_step (call : Oracle) (p0 : BitVec 64) (m : Zig.Mem) :
    (execFunc program call air_localArr [(Value.int false 64 p0)]).run m =
      (fun r => ((Value.int false 8 r.1), r.2)) <$> (Slices.localArr p0).run m := by
  conv => rhs; rw [Slices.localArr]
  simp (maxSteps := 2000000) only [air_sem, policy_localArr, entry_localArr, frame_localArr, source_12, callee_0]

theorem localArr_fix (args : List Value)
    (h : argsOk air_localArr air_localArr.params.toList args = true) :
    execFunc program gen air_localArr args = gen "slices.localArr" args := by
  replace h : argsOk air_localArr [0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOk (.int false 64) v0 = true := h0
  rw [valOk_int h0]
  refine StateT.ext fun m => ?_
  rw [localArr_step gen (v0.toBV 64)]
  simp only [air_sem]

/-- `slices.prevItem`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem prevItem_step (call : Oracle) (p0 : Zig.Ptr) (m : Zig.Mem) :
    (execFunc program call air_prevItem [(Value.ptr p0)]).run m =
      (fun r => ((Value.int false 32 r.1), r.2)) <$> (Slices.prevItem p0).run m := by
  conv => rhs; rw [Slices.prevItem]
  simp (maxSteps := 2000000) only [air_prevItem, air_sem, policy_prevItem, entry_prevItem, frame_prevItem, source_13]

theorem prevItem_fix (args : List Value)
    (h : argsOk air_prevItem air_prevItem.params.toList args = true) :
    execFunc program gen air_prevItem args = gen "slices.prevItem" args := by
  replace h : argsOk air_prevItem [0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOk (.ptr "many" true 1) v0 = true := h0
  rw [valOk_ptr (hs := by decide) h0]
  refine StateT.ext fun m => ?_
  rw [prevItem_step gen v0.toPtr]
  simp only [air_sem]

/-- `slices.second`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem second_step (call : Oracle) (p0 : Zig.Ptr) (m : Zig.Mem) :
    (execFunc program call air_second [(Value.ptr p0)]).run m =
      (fun r => ((Value.int false 32 r.1), r.2)) <$> (Slices.second p0).run m := by
  conv => rhs; rw [Slices.second]
  simp (maxSteps := 2000000) only [air_second, air_sem, policy_second, entry_second, frame_second, source_15]

theorem second_fix (args : List Value)
    (h : argsOk air_second air_second.params.toList args = true) :
    execFunc program gen air_second args = gen "slices.second" args := by
  replace h : argsOk air_second [0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOk (.ptr "many" true 1) v0 = true := h0
  rw [valOk_ptr (hs := by decide) h0]
  refine StateT.ext fun m => ?_
  rw [second_step gen v0.toPtr]
  simp only [air_sem]

set_option maxHeartbeats 1200000 in
/-- `slices.sentinelArr`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem sentinelArr_step (call : Oracle) (p0 : BitVec 64) (m : Zig.Mem) :
    (execFunc program call air_sentinelArr [(Value.int false 64 p0)]).run m =
      (fun r => ((Value.int false 8 r.1), r.2)) <$> (Slices.sentinelArr p0).run m := by
  conv => rhs; rw [Slices.sentinelArr]
  simp (maxSteps := 2000000) only [air_sem, policy_sentinelArr, entry_sentinelArr, frame_sentinelArr, source_16, callee_0]

theorem sentinelArr_fix (args : List Value)
    (h : argsOk air_sentinelArr air_sentinelArr.params.toList args = true) :
    execFunc program gen air_sentinelArr args = gen "slices.sentinelArr" args := by
  replace h : argsOk air_sentinelArr [0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOk (.int false 64) v0 = true := h0
  rw [valOk_int h0]
  refine StateT.ext fun m => ?_
  rw [sentinelArr_step gen (v0.toBV 64)]
  simp only [air_sem]

set_option maxHeartbeats 1000000 in
/-- `slices.subZ`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem subZ_step (call : Oracle) (p0 : Zig.Slice) (p1 : BitVec 64) (p2 : BitVec 64) (m : Zig.Mem) :
    (execFunc program call air_subZ [(Value.slice p0), (Value.int false 64 p1), (Value.int false 64 p2)]).run m =
      (fun r => ((Value.slice r.1), r.2)) <$> (Slices.subZ p0 p1 p2).run m := by
  conv => rhs; rw [Slices.subZ]
  simp (maxSteps := 2000000) only [air_subZ, air_sem, policy_subZ, entry_subZ, frame_subZ, source_17, callee_0, callee_4, callee_5]
  all_goals repeat (first
    | with_reducible rfl
    | (rw [checkSliceEnd_of ?bound]; (case bound => simp (config := { failIfUnchanged := false }) only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega); simp only [StateT.run_pure, pure_bind])
    | (rw [checkCopyLen_of ?bound]; (case bound => simp (config := { failIfUnchanged := false }) only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega); simp only [StateT.run_pure, pure_bind])
    | (refine (memcpy_count (by omega) ..).trans ?_)
    | (refine bind_congr_result fun _ h => ?_; first | (with_reducible replace h := add_ok h; simp (config := { failIfUnchanged := false }) only [le_toNat, lt_toNat, eq_toNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h) | (with_reducible replace h := sub_ok h; simp (config := { failIfUnchanged := false }) only [le_toNat, lt_toNat, eq_toNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h))
    | (refine ite_congr rfl (fun h => ?_) fun h => ?_ <;> simp (config := { failIfUnchanged := false }) only [le_toNat, lt_toNat, eq_toNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h)
    | (refine bind_congr fun _ => ?_)
    | (refine ite_congr rfl (fun _ => ?_) fun _ => ?_)
    | rfl)

theorem subZ_fix (args : List Value)
    (h : argsOk air_subZ air_subZ.params.toList args = true) :
    execFunc program gen air_subZ args = gen "slices.subZ" args := by
  replace h : argsOk air_subZ [0, 1, 1] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain ⟨v1, args, rfl, h1, h⟩ := argsOk_cons h
  obtain ⟨v2, args, rfl, h2, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOk (.ptr "slice" true 10) v0 = true := h0
  rw [valOk_slice h0]
  replace h1 : valOk (.int false 64) v1 = true := h1
  rw [valOk_int h1]
  replace h2 : valOk (.int false 64) v2 = true := h2
  rw [valOk_int h2]
  refine StateT.ext fun m => ?_
  rw [subZ_step gen v0.toSlice (v1.toBV 64) (v2.toBV 64)]
  simp only [air_sem]


/-- The generated exits of `slices.sumZ` as AIR exits. -/
def enc_sumZ : Slices.sumZExit → Exit
  | .ret v => .ret (Value.int false 32 v)
  | .br7 => .br 7 .void
  | .br5 => .br 5 .void
  | .rep6 => .rep 6

set_option maxHeartbeats 600000 in
theorem sumZ_loop6_body (call : Oracle) (args : List Value) (slots : List (InstId × Zig.Ptr)) (env : Env) (st : Frame) (x0 : Zig.Ptr)
    (h0 : env 0 = some (0, (Value.ptr x0))) (h1 : env 1 = some (5, .cell 1 5 [])) (h3 : env 3 = some (6, .cell 3 6 [])) (s : Slices.sumZLocals) (m : Zig.Mem) :
    ((execIteration ⟨program, air_sumZ, args, call, (fun _ => none), slots⟩ (Array.toList #[⟨7, 3, (.block #[⟨30, 3, (.line 4)⟩,
    ⟨8, 7, (.load (.inst 3))⟩,
    ⟨31, 3, (.line 4)⟩,
    ⟨9, 10, (.ptrElemVal (.inst 0) (.inst 8))⟩,
    ⟨10, 11, (.cmp .ne (.inst 9) (.int 10 (0 : Int)))⟩,
    ⟨11, 8, (.condBr (.inst 10) #[⟨32, 3, (.line 4)⟩,
    ⟨12, 1, (.load (.inst 1))⟩,
    ⟨13, 7, (.load (.inst 3))⟩,
    ⟨33, 3, (.line 4)⟩,
    ⟨14, 10, (.ptrElemVal (.inst 0) (.inst 13))⟩,
    ⟨15, 1, (.intCast false (.inst 14))⟩,
    ⟨34, 3, (.line 4)⟩,
    ⟨16, 1, (.arith .add .checked (.inst 12) (.inst 15))⟩,
    ⟨17, 3, (.store (.inst 1) (.inst 16))⟩,
    ⟨35, 3, (.line 4)⟩,
    ⟨36, 3, (.dbg none none)⟩,
    ⟨37, 3, (.line 4)⟩,
    ⟨18, 7, (.load (.inst 3))⟩,
    ⟨38, 3, (.line 4)⟩,
    ⟨19, 7, (.arith .add .checked (.inst 18) (.int 7 (1 : Int)))⟩,
    ⟨20, 3, (.store (.inst 3) (.inst 19))⟩,
    ⟨21, 8, (.br 7 .void)⟩] #[⟨22, 8, (.br 5 .void)⟩])⟩])⟩,
    ⟨23, 8, (.repeat 6)⟩]) env).run (Frame.setCell (Frame.setCell st 1 (some (Value.int false 32 s.sum))) 3 (some (Value.int false 64 s.i)))).run m =
      ((fun r => (enc_sumZ r.1, (Frame.setCell (Frame.setCell st 1 (some (Value.int false 32 r.2.sum))) 3 (some (Value.int false 64 r.2.i))))) <$> (Slices.sumZ.loop6 x0).run s).run m := by
  conv => rhs; rw [Slices.sumZ.loop6]
  simp (maxSteps := 2000000) only [air_sumZ_name, air_sumZ_dialect, air_sumZ_body, air_sumZ_types, air_sumZ_layouts, air_sumZ_params, air_sumZ_abiCalls, air_sumZ_ioModel, air_sem, enc_sumZ, policy_sumZ, entry_sumZ, frame_sumZ, source_20, h0, h1, h3, Env.val, Frame.cell]
  all_goals repeat (first
    | with_reducible rfl
    | (refine bind_congr fun _ => ?_)
    | (refine ite_congr rfl (fun _ => ?_) fun _ => ?_)
    | rfl)

theorem sumZ_loop6_comm (call : Oracle) (args : List Value) (slots : List (InstId × Zig.Ptr)) (env : Env) (st : Frame) (x0 : Zig.Ptr)
    (h0 : env 0 = some (0, (Value.ptr x0))) (h1 : env 1 = some (5, .cell 1 5 [])) (h3 : env 3 = some (6, .cell 3 6 [])) (s : Slices.sumZLocals) :
    (execLoop ⟨program, air_sumZ, args, call, (fun _ => none), slots⟩ 6 #[⟨7, 3, (.block #[⟨30, 3, (.line 4)⟩,
    ⟨8, 7, (.load (.inst 3))⟩,
    ⟨31, 3, (.line 4)⟩,
    ⟨9, 10, (.ptrElemVal (.inst 0) (.inst 8))⟩,
    ⟨10, 11, (.cmp .ne (.inst 9) (.int 10 (0 : Int)))⟩,
    ⟨11, 8, (.condBr (.inst 10) #[⟨32, 3, (.line 4)⟩,
    ⟨12, 1, (.load (.inst 1))⟩,
    ⟨13, 7, (.load (.inst 3))⟩,
    ⟨33, 3, (.line 4)⟩,
    ⟨14, 10, (.ptrElemVal (.inst 0) (.inst 13))⟩,
    ⟨15, 1, (.intCast false (.inst 14))⟩,
    ⟨34, 3, (.line 4)⟩,
    ⟨16, 1, (.arith .add .checked (.inst 12) (.inst 15))⟩,
    ⟨17, 3, (.store (.inst 1) (.inst 16))⟩,
    ⟨35, 3, (.line 4)⟩,
    ⟨36, 3, (.dbg none none)⟩,
    ⟨37, 3, (.line 4)⟩,
    ⟨18, 7, (.load (.inst 3))⟩,
    ⟨38, 3, (.line 4)⟩,
    ⟨19, 7, (.arith .add .checked (.inst 18) (.int 7 (1 : Int)))⟩,
    ⟨20, 3, (.store (.inst 3) (.inst 19))⟩,
    ⟨21, 8, (.br 7 .void)⟩] #[⟨22, 8, (.br 5 .void)⟩])⟩])⟩,
    ⟨23, 8, (.repeat 6)⟩] env).run (Frame.setCell (Frame.setCell st 1 (some (Value.int false 32 s.sum))) 3 (some (Value.int false 64 s.i))) =
      mapRes enc_sumZ (fun s : Slices.sumZLocals => (Frame.setCell (Frame.setCell st 1 (some (Value.int false 32 s.sum))) 3 (some (Value.int false 64 s.i)))) <$> (Zig.loop (Slices.sumZ.loop6 x0) Slices.sumZ.again6).run s := by
  unfold execLoop
  exact loop_comm _ _ (Exit.again 6) Slices.sumZ.again6 enc_sumZ (fun s : Slices.sumZLocals => (Frame.setCell (Frame.setCell st 1 (some (Value.int false 32 s.sum))) 3 (some (Value.int false 64 s.i))))
    (fun s => StateT.ext fun m => sumZ_loop6_body call args slots env st x0 h0 h1 h3 s m)
    (by intro e; cases e <;> rfl) s

theorem sumZ_loop6_exits (x0 : Zig.Ptr) (s : Slices.sumZLocals) (m : Zig.Mem) (r : (Slices.sumZExit × Slices.sumZLocals) × Zig.Mem)
    (hr : (((Zig.loop (Slices.sumZ.loop6 x0) Slices.sumZ.again6).run s).run m).run = some (.ok r)) :
    Exit.again 6 (enc_sumZ r.1.1) = false ∧ exitOk [5] [] (enc_sumZ r.1.1) = true := by
  let env : Env := (Env.set (Env.set (Env.set (fun _ => none) 0 0 (Value.ptr x0)) 1 5 (.cell 1 5 [])) 3 6 (.cell 3 6 []))
  exact ok_transfer (F := fun s : Slices.sumZLocals => (Frame.setCell (Frame.setCell ({} : Frame) 1 (some (Value.int false 32 s.sum))) 3 (some (Value.int false 64 s.i))))
    (sumZ_loop6_comm (fun _ _ => StateT.lift stuck) [] [] env {} x0 (by simp [env, Env.set]) (by simp [env, Env.set]) (by simp [env, Env.set]) s)
    (execLoop_ok _ 6 _ env [5] [] (by simp [wfBody, wfInst, wfCases])) m r hr

theorem sumZ_loop6 (call : Oracle) (args : List Value) (slots : List (InstId × Zig.Ptr)) (env : Env) (st : Frame) (B : Array Inst)
    (hB : B = #[⟨7, 3, (.block #[⟨30, 3, (.line 4)⟩,
    ⟨8, 7, (.load (.inst 3))⟩,
    ⟨31, 3, (.line 4)⟩,
    ⟨9, 10, (.ptrElemVal (.inst 0) (.inst 8))⟩,
    ⟨10, 11, (.cmp .ne (.inst 9) (.int 10 (0 : Int)))⟩,
    ⟨11, 8, (.condBr (.inst 10) #[⟨32, 3, (.line 4)⟩,
    ⟨12, 1, (.load (.inst 1))⟩,
    ⟨13, 7, (.load (.inst 3))⟩,
    ⟨33, 3, (.line 4)⟩,
    ⟨14, 10, (.ptrElemVal (.inst 0) (.inst 13))⟩,
    ⟨15, 1, (.intCast false (.inst 14))⟩,
    ⟨34, 3, (.line 4)⟩,
    ⟨16, 1, (.arith .add .checked (.inst 12) (.inst 15))⟩,
    ⟨17, 3, (.store (.inst 1) (.inst 16))⟩,
    ⟨35, 3, (.line 4)⟩,
    ⟨36, 3, (.dbg none none)⟩,
    ⟨37, 3, (.line 4)⟩,
    ⟨18, 7, (.load (.inst 3))⟩,
    ⟨38, 3, (.line 4)⟩,
    ⟨19, 7, (.arith .add .checked (.inst 18) (.int 7 (1 : Int)))⟩,
    ⟨20, 3, (.store (.inst 3) (.inst 19))⟩,
    ⟨21, 8, (.br 7 .void)⟩] #[⟨22, 8, (.br 5 .void)⟩])⟩])⟩,
    ⟨23, 8, (.repeat 6)⟩])
    (h0 : env 0 = some (0, (Value.ptr (Value.toPtr (env.val 0))))) (h1 : env 1 = some (5, .cell 1 5 [])) (h3 : env 3 = some (6, .cell 3 6 []))
    (hc1 : st.cells 1 = some (Value.int false 32 (Value.toBV 32 (st.cell 1)))) (hc3 : st.cells 3 = some (Value.int false 64 (Value.toBV 64 (st.cell 3)))) :
    (execLoop ⟨program, air_sumZ, args, call, (fun _ => none), slots⟩ 6 B env).run st =
      mapRes enc_sumZ (fun s : Slices.sumZLocals => (Frame.setCell (Frame.setCell st 1 (some (Value.int false 32 s.sum))) 3 (some (Value.int false 64 s.i)))) <$>
        (Zig.loop (Slices.sumZ.loop6 (Value.toPtr (env.val 0))) Slices.sumZ.again6).run { (default : Slices.sumZLocals) with sum := (Value.toBV 32 (st.cell 1)), i := (Value.toBV 64 (st.cell 3)) } := by
  subst hB
  have e : (Frame.setCell (Frame.setCell st 1 (some (Value.int false 32 { (default : Slices.sumZLocals) with sum := (Value.toBV 32 (st.cell 1)), i := (Value.toBV 64 (st.cell 3)) }.sum))) 3 (some (Value.int false 64 { (default : Slices.sumZLocals) with sum := (Value.toBV 32 (st.cell 1)), i := (Value.toBV 64 (st.cell 3)) }.i))) = st := by
    dsimp only
    rw [Frame.setCell_eq _ _ _ hc1, Frame.setCell_eq _ _ _ hc3]
  conv => lhs; rw [← e]
  exact sumZ_loop6_comm call args slots env st (Value.toPtr (env.val 0)) h0 h1 h3 { (default : Slices.sumZLocals) with sum := (Value.toBV 32 (st.cell 1)), i := (Value.toBV 64 (st.cell 3)) }

set_option maxHeartbeats 800000 in
/-- `slices.sumZ`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem sumZ_step (call : Oracle) (p0 : Zig.Ptr) (m : Zig.Mem) :
    (execFunc program call air_sumZ [(Value.ptr p0)]).run m =
      (fun r => ((Value.int false 32 r.1), r.2)) <$> (Slices.sumZ p0).run m := by
  conv => rhs; rw [Slices.sumZ]
  simp (maxSteps := 2000000) only [air_sumZ_name, air_sumZ_dialect, air_sumZ_body, air_sumZ_types, air_sumZ_layouts, air_sumZ_params, air_sumZ_abiCalls, air_sumZ_ioModel, air_sem, enc_sumZ, policy_sumZ, entry_sumZ, frame_sumZ, source_20, sumZ_loop6, Env.val, Frame.cell]
  all_goals repeat (first
    | with_reducible rfl
    | (refine bind_congr_ok _ _ (fun r hr => sumZ_loop6_exits _ _ _ r hr) ?_
       rintro ⟨⟨e, s⟩, m⟩ ⟨ha, hk⟩
       cases e <;> simp (config := { failIfUnchanged := false }) (maxSteps := 2000000) only [air_sumZ_name, air_sumZ_dialect, air_sumZ_body, air_sumZ_types, air_sumZ_layouts, air_sumZ_params, air_sumZ_abiCalls, air_sumZ_ioModel, air_sem, enc_sumZ, policy_sumZ, entry_sumZ, frame_sumZ, source_20, sumZ_loop6, Env.val, Frame.cell, Exit.again, exitOk] at ha hk ⊢)
    | (refine bind_congr fun _ => ?_)
    | (refine ite_congr rfl (fun _ => ?_) fun _ => ?_)
    | rfl)

theorem sumZ_fix (args : List Value)
    (h : argsOk air_sumZ air_sumZ.params.toList args = true) :
    execFunc program gen air_sumZ args = gen "slices.sumZ" args := by
  replace h : argsOk air_sumZ [0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOk (.ptr "many" true 10) v0 = true := h0
  rw [valOk_ptr (hs := by decide) h0]
  refine StateT.ext fun m => ?_
  rw [sumZ_step gen v0.toPtr]
  simp only [air_sem]

/-- The generated program satisfies every certified function's AIR equation. -/
theorem gen_fixpoint : Fixpoint program gen table :=
  ⟨(by intro f args hp ha; rw [lookup_at] at hp; cases hp; exact at_fix args ha), (by intro f args hp ha; rw [lookup_bump] at hp; cases hp; exact bump_fix args ha), (by intro f args hp ha; rw [lookup_bumpAt] at hp; cases hp; exact bumpAt_fix args ha), (by intro f args hp ha; rw [lookup_clear] at hp; cases hp; exact clear_fix args ha), (by intro f args hp ha; rw [lookup_colorName] at hp; cases hp; exact colorName_fix args ha), (by intro f args hp ha; rw [lookup_copy] at hp; cases hp; exact copy_fix args ha), (by intro f args hp ha; rw [lookup_copyWithin] at hp; cases hp; exact copyWithin_fix args ha), (by intro f args hp ha; rw [lookup_factorial] at hp; cases hp; exact factorial_fix args ha), (by intro f args hp ha; rw [lookup_failName] at hp; cases hp; exact failName_fix args ha), (by intro f args hp ha; rw [lookup_fill] at hp; cases hp; exact fill_fix args ha), (by intro f args hp ha; rw [lookup_indexOfScalar] at hp; cases hp; exact indexOfScalar_fix args ha), (by intro f args hp ha; rw [lookup_lenOr] at hp; cases hp; exact lenOr_fix args ha), (by intro f args hp ha; rw [lookup_localArr] at hp; cases hp; exact localArr_fix args ha), (by intro f args hp ha; rw [lookup_prevItem] at hp; cases hp; exact prevItem_fix args ha), (by intro f args hp ha; rw [lookup_second] at hp; cases hp; exact second_fix args ha), (by intro f args hp ha; rw [lookup_sentinelArr] at hp; cases hp; exact sentinelArr_fix args ha), (by intro f args hp ha; rw [lookup_subZ] at hp; cases hp; exact subZ_fix args ha), (by intro f args hp ha; rw [lookup_sumZ] at hp; cases hp; exact sumZ_fix args ha), trivial⟩

/-- The AIR semantics restricted to the certified names, using the complete original
program's lookup and cost policy, is below the
generated program: every terminating AIR behaviour is the generated definition's. -/
theorem run_le_gen : Lean.Order.PartialOrder.rel (runOn program table) gen :=
  run_le_of_table gen_fixpoint

/-- `slices.at` makes no certified call: its AIR semantics equals the generated definition. -/
theorem at_run (p0 : Zig.Ptr) (p1 : BitVec 64) (m : Zig.Mem) :
    (runOn program table "slices.at" [(Value.ptr p0), (Value.int false 64 p1)]).run m =
      (fun r => ((Value.int false 32 r.1), r.2)) <$> (Slices.«at» p0 p1).run m := by
  rw [runOn_of_lookup (by decide) lookup_at]
  exact at_step _ p0 p1 m

theorem at_complete (p0 : Zig.Ptr) (p1 : BitVec 64) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun r => ((Value.int false 32 r.1), r.2)) <$> (Slices.«at» p0 p1).run m)
      ((runOn program table "slices.at" [(Value.ptr p0), (Value.int false 64 p1)]).run m) :=
  rel_of_eq (at_run p0 p1 m).symm

/-- `slices.bump` makes no certified call: its AIR semantics equals the generated definition. -/
theorem bump_run  (m : Zig.Mem) :
    (runOn program table "slices.bump" []).run m =
      (fun r => ((Value.int false 32 r.1), r.2)) <$> (Slices.bump ).run m := by
  rw [runOn_of_lookup (by decide) lookup_bump]
  exact bump_step _  m

theorem bump_complete  (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun r => ((Value.int false 32 r.1), r.2)) <$> (Slices.bump ).run m)
      ((runOn program table "slices.bump" []).run m) :=
  rel_of_eq (bump_run  m).symm

/-- `slices.bumpAt` makes no certified call: its AIR semantics equals the generated definition. -/
theorem bumpAt_run (p0 : Zig.Ptr) (p1 : BitVec 64) (m : Zig.Mem) :
    (runOn program table "slices.bumpAt" [(Value.ptr p0), (Value.int false 64 p1)]).run m =
      (fun r => ((Value.int false 8 r.1), r.2)) <$> (Slices.bumpAt p0 p1).run m := by
  rw [runOn_of_lookup (by decide) lookup_bumpAt]
  exact bumpAt_step _ p0 p1 m

theorem bumpAt_complete (p0 : Zig.Ptr) (p1 : BitVec 64) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun r => ((Value.int false 8 r.1), r.2)) <$> (Slices.bumpAt p0 p1).run m)
      ((runOn program table "slices.bumpAt" [(Value.ptr p0), (Value.int false 64 p1)]).run m) :=
  rel_of_eq (bumpAt_run p0 p1 m).symm

/-- `slices.clear` makes no certified call: its AIR semantics equals the generated definition. -/
theorem clear_run (p0 : Zig.Slice) (m : Zig.Mem) :
    (runOn program table "slices.clear" [(Value.slice p0)]).run m =
      (fun r => (Value.void, r.2)) <$> (Slices.clear p0).run m := by
  rw [runOn_of_lookup (by decide) lookup_clear]
  exact clear_step _ p0 m

theorem clear_complete (p0 : Zig.Slice) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun r => (Value.void, r.2)) <$> (Slices.clear p0).run m)
      ((runOn program table "slices.clear" [(Value.slice p0)]).run m) :=
  rel_of_eq (clear_run p0 m).symm

/-- `slices.colorName` makes no certified call: its AIR semantics equals the generated definition. -/
theorem colorName_run (p0 : enum_slices'Color) (m : Zig.Mem) :
    (runOn program table "slices.colorName" [(Value.int false 2 (enum_slices'Color.bits p0))]).run m =
      (fun r => ((Value.slice r.1), r.2)) <$> (Slices.colorName p0).run m := by
  rw [runOn_of_lookup (by decide) lookup_colorName]
  exact colorName_step _ p0 m

theorem colorName_complete (p0 : enum_slices'Color) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun r => ((Value.slice r.1), r.2)) <$> (Slices.colorName p0).run m)
      ((runOn program table "slices.colorName" [(Value.int false 2 (enum_slices'Color.bits p0))]).run m) :=
  rel_of_eq (colorName_run p0 m).symm

/-- `slices.copy` makes no certified call: its AIR semantics equals the generated definition. -/
theorem copy_run (p0 : Zig.Slice) (p1 : Zig.Slice) (m : Zig.Mem) :
    (runOn program table "slices.copy" [(Value.slice p0), (Value.slice p1)]).run m =
      (fun r => (Value.void, r.2)) <$> (Slices.copy p0 p1).run m := by
  rw [runOn_of_lookup (by decide) lookup_copy]
  exact copy_step _ p0 p1 m

theorem copy_complete (p0 : Zig.Slice) (p1 : Zig.Slice) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun r => (Value.void, r.2)) <$> (Slices.copy p0 p1).run m)
      ((runOn program table "slices.copy" [(Value.slice p0), (Value.slice p1)]).run m) :=
  rel_of_eq (copy_run p0 p1 m).symm

/-- `slices.copyWithin` makes no certified call: its AIR semantics equals the generated definition. -/
theorem copyWithin_run (p0 : Zig.Slice) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (m : Zig.Mem) :
    (runOn program table "slices.copyWithin" [(Value.slice p0), (Value.int false 64 p1), (Value.int false 64 p2), (Value.int false 64 p3)]).run m =
      (fun r => (Value.void, r.2)) <$> (Slices.copyWithin p0 p1 p2 p3).run m := by
  rw [runOn_of_lookup (by decide) lookup_copyWithin]
  exact copyWithin_step _ p0 p1 p2 p3 m

theorem copyWithin_complete (p0 : Zig.Slice) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun r => (Value.void, r.2)) <$> (Slices.copyWithin p0 p1 p2 p3).run m)
      ((runOn program table "slices.copyWithin" [(Value.slice p0), (Value.int false 64 p1), (Value.int false 64 p2), (Value.int false 64 p3)]).run m) :=
  rel_of_eq (copyWithin_run p0 p1 p2 p3 m).symm

/-- `slices.factorial` makes no certified call: its AIR semantics equals the generated definition. -/
theorem factorial_run (p0 : BitVec 64) (m : Zig.Mem) :
    (runOn program table "slices.factorial" [(Value.int false 64 p0)]).run m =
      (fun v => ((Value.int false 16 v), m)) <$> Slices.factorial p0 := by
  rw [runOn_of_lookup (by decide) lookup_factorial]
  exact factorial_step _ p0 m

theorem factorial_complete (p0 : BitVec 64) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun v => ((Value.int false 16 v), m)) <$> Slices.factorial p0)
      ((runOn program table "slices.factorial" [(Value.int false 64 p0)]).run m) :=
  rel_of_eq (factorial_run p0 m).symm

/-- `slices.failName` makes no certified call: its AIR semantics equals the generated definition. -/
theorem failName_run (p0 : BitVec 8) (m : Zig.Mem) :
    (runOn program table "slices.failName" [(Value.int false 8 p0)]).run m =
      (fun r => ((Value.slice r.1), r.2)) <$> (Slices.failName p0).run m := by
  rw [runOn_of_lookup (by decide) lookup_failName]
  exact failName_step _ p0 m

theorem failName_complete (p0 : BitVec 8) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun r => ((Value.slice r.1), r.2)) <$> (Slices.failName p0).run m)
      ((runOn program table "slices.failName" [(Value.int false 8 p0)]).run m) :=
  rel_of_eq (failName_run p0 m).symm

/-- `slices.fill` makes no certified call: its AIR semantics equals the generated definition. -/
theorem fill_run (p0 : Zig.Slice) (p1 : BitVec 8) (m : Zig.Mem) :
    (runOn program table "slices.fill" [(Value.slice p0), (Value.int false 8 p1)]).run m =
      (fun r => (Value.void, r.2)) <$> (Slices.fill p0 p1).run m := by
  rw [runOn_of_lookup (by decide) lookup_fill]
  exact fill_step _ p0 p1 m

theorem fill_complete (p0 : Zig.Slice) (p1 : BitVec 8) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun r => (Value.void, r.2)) <$> (Slices.fill p0 p1).run m)
      ((runOn program table "slices.fill" [(Value.slice p0), (Value.int false 8 p1)]).run m) :=
  rel_of_eq (fill_run p0 p1 m).symm

/-- `slices.indexOfScalar` makes no certified call: its AIR semantics equals the generated definition. -/
theorem indexOfScalar_run (p0 : BitVec 8) (m : Zig.Mem) :
    (runOn program table "slices.indexOfScalar" [(Value.int false 8 p0)]).run m =
      (fun r => ((Value.ofOpt (fun x => (Value.int false 64 x)) r.1), r.2)) <$> (Slices.indexOfScalar p0).run m := by
  rw [runOn_of_lookup (by decide) lookup_indexOfScalar]
  exact indexOfScalar_step _ p0 m

theorem indexOfScalar_complete (p0 : BitVec 8) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun r => ((Value.ofOpt (fun x => (Value.int false 64 x)) r.1), r.2)) <$> (Slices.indexOfScalar p0).run m)
      ((runOn program table "slices.indexOfScalar" [(Value.int false 8 p0)]).run m) :=
  rel_of_eq (indexOfScalar_run p0 m).symm

/-- `slices.lenOr` makes no certified call: its AIR semantics equals the generated definition. -/
theorem lenOr_run (p0 : Option (Zig.Slice)) (m : Zig.Mem) :
    (runOn program table "slices.lenOr" [(Value.ofOpt (fun x => (Value.slice x)) p0)]).run m =
      (fun r => ((Value.int false 64 r.1), r.2)) <$> (Slices.lenOr p0).run m := by
  rw [runOn_of_lookup (by decide) lookup_lenOr]
  exact lenOr_step _ p0 m

theorem lenOr_complete (p0 : Option (Zig.Slice)) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun r => ((Value.int false 64 r.1), r.2)) <$> (Slices.lenOr p0).run m)
      ((runOn program table "slices.lenOr" [(Value.ofOpt (fun x => (Value.slice x)) p0)]).run m) :=
  rel_of_eq (lenOr_run p0 m).symm

/-- `slices.localArr` makes no certified call: its AIR semantics equals the generated definition. -/
theorem localArr_run (p0 : BitVec 64) (m : Zig.Mem) :
    (runOn program table "slices.localArr" [(Value.int false 64 p0)]).run m =
      (fun r => ((Value.int false 8 r.1), r.2)) <$> (Slices.localArr p0).run m := by
  rw [runOn_of_lookup (by decide) lookup_localArr]
  exact localArr_step _ p0 m

theorem localArr_complete (p0 : BitVec 64) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun r => ((Value.int false 8 r.1), r.2)) <$> (Slices.localArr p0).run m)
      ((runOn program table "slices.localArr" [(Value.int false 64 p0)]).run m) :=
  rel_of_eq (localArr_run p0 m).symm

/-- `slices.prevItem` makes no certified call: its AIR semantics equals the generated definition. -/
theorem prevItem_run (p0 : Zig.Ptr) (m : Zig.Mem) :
    (runOn program table "slices.prevItem" [(Value.ptr p0)]).run m =
      (fun r => ((Value.int false 32 r.1), r.2)) <$> (Slices.prevItem p0).run m := by
  rw [runOn_of_lookup (by decide) lookup_prevItem]
  exact prevItem_step _ p0 m

theorem prevItem_complete (p0 : Zig.Ptr) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun r => ((Value.int false 32 r.1), r.2)) <$> (Slices.prevItem p0).run m)
      ((runOn program table "slices.prevItem" [(Value.ptr p0)]).run m) :=
  rel_of_eq (prevItem_run p0 m).symm

/-- `slices.second` makes no certified call: its AIR semantics equals the generated definition. -/
theorem second_run (p0 : Zig.Ptr) (m : Zig.Mem) :
    (runOn program table "slices.second" [(Value.ptr p0)]).run m =
      (fun r => ((Value.int false 32 r.1), r.2)) <$> (Slices.second p0).run m := by
  rw [runOn_of_lookup (by decide) lookup_second]
  exact second_step _ p0 m

theorem second_complete (p0 : Zig.Ptr) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun r => ((Value.int false 32 r.1), r.2)) <$> (Slices.second p0).run m)
      ((runOn program table "slices.second" [(Value.ptr p0)]).run m) :=
  rel_of_eq (second_run p0 m).symm

/-- `slices.sentinelArr` makes no certified call: its AIR semantics equals the generated definition. -/
theorem sentinelArr_run (p0 : BitVec 64) (m : Zig.Mem) :
    (runOn program table "slices.sentinelArr" [(Value.int false 64 p0)]).run m =
      (fun r => ((Value.int false 8 r.1), r.2)) <$> (Slices.sentinelArr p0).run m := by
  rw [runOn_of_lookup (by decide) lookup_sentinelArr]
  exact sentinelArr_step _ p0 m

theorem sentinelArr_complete (p0 : BitVec 64) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun r => ((Value.int false 8 r.1), r.2)) <$> (Slices.sentinelArr p0).run m)
      ((runOn program table "slices.sentinelArr" [(Value.int false 64 p0)]).run m) :=
  rel_of_eq (sentinelArr_run p0 m).symm

/-- `slices.subZ` makes no certified call: its AIR semantics equals the generated definition. -/
theorem subZ_run (p0 : Zig.Slice) (p1 : BitVec 64) (p2 : BitVec 64) (m : Zig.Mem) :
    (runOn program table "slices.subZ" [(Value.slice p0), (Value.int false 64 p1), (Value.int false 64 p2)]).run m =
      (fun r => ((Value.slice r.1), r.2)) <$> (Slices.subZ p0 p1 p2).run m := by
  rw [runOn_of_lookup (by decide) lookup_subZ]
  exact subZ_step _ p0 p1 p2 m

theorem subZ_complete (p0 : Zig.Slice) (p1 : BitVec 64) (p2 : BitVec 64) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun r => ((Value.slice r.1), r.2)) <$> (Slices.subZ p0 p1 p2).run m)
      ((runOn program table "slices.subZ" [(Value.slice p0), (Value.int false 64 p1), (Value.int false 64 p2)]).run m) :=
  rel_of_eq (subZ_run p0 p1 p2 m).symm

/-- `slices.sumZ` makes no certified call: its AIR semantics equals the generated definition. -/
theorem sumZ_run (p0 : Zig.Ptr) (m : Zig.Mem) :
    (runOn program table "slices.sumZ" [(Value.ptr p0)]).run m =
      (fun r => ((Value.int false 32 r.1), r.2)) <$> (Slices.sumZ p0).run m := by
  rw [runOn_of_lookup (by decide) lookup_sumZ]
  exact sumZ_step _ p0 m

theorem sumZ_complete (p0 : Zig.Ptr) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun r => ((Value.int false 32 r.1), r.2)) <$> (Slices.sumZ p0).run m)
      ((runOn program table "slices.sumZ" [(Value.ptr p0)]).run m) :=
  rel_of_eq (sumZ_run p0 m).symm

def typed_sumSlice (args : List Value) : Bool := argsOk air_sumSlice air_sumSlice.params.toList args
theorem typed_sumSlice_ok (p0 : Zig.Slice) : typed_sumSlice [(Value.slice p0)] = true := rfl

/-- The caller of a function read each of its slices (`Zig.readSlice`) from `m₀`. -/
def viewReady (m₀ : Zig.Mem) : String → List Value → Prop
  | "slices.sumSlice", args =>
    (∀ s, args[0]? = some (Value.slice s) → ∃ a, readAt m₀ (Zig.readSlice (BitVec 32) 4 s) = pure a)
  | _, _ => True

/-- The generated definitions as the answers to a view's calls, from the memory `m₀` of the
outermost call: each gets the items that `Zig.readSlice` reads there (`readAt`). -/
def viewGen (m₀ : Zig.Mem) : Oracle
  | "slices.sumSlice", args =>
    if typed_sumSlice args then StateT.lift (do
      let a0 ← readAt m₀ (Zig.readSlice (BitVec 32) 4 ((args.getD 0 .void).toSlice))
      (fun v => (Value.int false 32 v)) <$> Slices.sumSlice a0)
    else StateT.lift stuck
  | _, _ => StateT.lift stuck

theorem viewGen_sumSlice (m₀ : Zig.Mem) (p0 : Zig.Slice) (a0 : Array (BitVec 32)) (r0 : readAt m₀ (Zig.readSlice (BitVec 32) 4 p0) = pure a0) (m : Zig.Mem) :
    (viewGen m₀ "slices.sumSlice" [Value.slice p0]).run m = (fun v => ((Value.int false 32 v), m)) <$> Slices.sumSlice a0 := by
  simp only [viewGen, typed_sumSlice_ok, r0, air_sem]

/-- The items of `slices.sumSlice`'s slice parameters, by their `arg` instruction. -/
def view_sumSlice (a0 : Array (BitVec 32)) : InstId → Option (Array Value) :=
  fun k => if k = 0 then some (a0.map (fun x => (Value.int false 32 x))) else none

/-- The item type of each viewed slice. -/
def viewTy_sumSlice : InstId → TyId :=
  fun k => if k = 0 then 1 else 0


/-- The generated exits of `slices.sumSlice` as AIR exits. -/
def enc_sumSlice : Slices.sumSliceExit → Exit
  | .ret v => .ret (Value.int false 32 v)
  | .br9 => .br 9 .void
  | .br6 => .br 6 .void
  | .rep7 => .rep 7

set_option maxHeartbeats 600000 in
theorem sumSlice_loop7_body (call : Oracle) (a0 : Array (BitVec 32)) (p0 : Zig.Slice) (hs0 : a0.size = p0.len.toNat) (args : List Value) (slots : List (InstId × Zig.Ptr)) (env : Env) (st : Frame) (x5 : BitVec 64)
    (h0 : env 0 = some (0, (Value.slice p0))) (h5 : env 5 = some (5, (Value.int false 64 x5))) (h1 : env 1 = some (3, .cell 1 3 [])) (h3 : env 3 = some (4, .cell 3 4 [])) (s : Slices.sumSliceLocals) (m : Zig.Mem) :
    ((execIteration ⟨program, air_sumSlice, args, call, (view_sumSlice a0), slots⟩ (Array.toList #[⟨8, 5, (.load (.inst 3))⟩,
    ⟨9, 2, (.block #[⟨10, 7, (.bitcast false (.inst 8))⟩,
    ⟨11, 7, (.bitcast false (.inst 5))⟩,
    ⟨12, 8, (.cmp .lt (.inst 10) (.inst 11))⟩,
    ⟨13, 6, (.condBr (.inst 12) #[⟨14, 1, (.sliceElemVal (.inst 0) (.inst 8))⟩,
    ⟨28, 2, (.dbg (some "x") (some (.inst 14)))⟩,
    ⟨29, 2, (.line 3)⟩,
    ⟨15, 1, (.load (.inst 1))⟩,
    ⟨30, 2, (.line 3)⟩,
    ⟨16, 1, (.arith .add .checked (.inst 15) (.inst 14))⟩,
    ⟨17, 2, (.store (.inst 1) (.inst 16))⟩,
    ⟨31, 2, (.line 3)⟩,
    ⟨32, 2, (.dbg none none)⟩,
    ⟨18, 6, (.br 9 .void)⟩] #[⟨19, 6, (.br 6 .void)⟩])⟩])⟩,
    ⟨20, 5, (.arith .add .unchecked (.inst 8) (.int 5 (1 : Int)))⟩,
    ⟨21, 2, (.store (.inst 3) (.inst 20))⟩,
    ⟨22, 6, (.repeat 7)⟩]) env).run (Frame.setCell (Frame.setCell st 1 (some (Value.int false 32 s.t))) 3 (some (Value.int false 64 s.local3)))).run m =
      (fun r => ((enc_sumSlice r.1, (Frame.setCell (Frame.setCell st 1 (some (Value.int false 32 r.2.t))) 3 (some (Value.int false 64 r.2.local3)))), m)) <$> (Slices.sumSlice.loop7 a0 x5).run s := by
  conv => rhs; rw [Slices.sumSlice.loop7]
  simp (maxSteps := 2000000) only [air_sumSlice_name, air_sumSlice_dialect, air_sumSlice_body, air_sumSlice_types, air_sumSlice_layouts, air_sumSlice_params, air_sumSlice_abiCalls, air_sumSlice_ioModel, air_sem, enc_sumSlice, policy_sumSlice, entry_sumSlice, frame_sumSlice, source_19, execFuncV, view_sumSlice, len_of_size hs0, hs0, h0, h5, h1, h3, Env.val, Frame.cell]
  all_goals repeat (first
    | with_reducible rfl
    | (refine bind_congr fun _ => ?_)
    | (refine ite_congr rfl (fun _ => ?_) fun _ => ?_)
    | rfl)

theorem sumSlice_loop7_comm (call : Oracle) (a0 : Array (BitVec 32)) (p0 : Zig.Slice) (hs0 : a0.size = p0.len.toNat) (args : List Value) (slots : List (InstId × Zig.Ptr)) (env : Env) (st : Frame) (x5 : BitVec 64)
    (h0 : env 0 = some (0, (Value.slice p0))) (h5 : env 5 = some (5, (Value.int false 64 x5))) (h1 : env 1 = some (3, .cell 1 3 [])) (h3 : env 3 = some (4, .cell 3 4 [])) (s : Slices.sumSliceLocals) (m : Zig.Mem) :
    ((execLoop ⟨program, air_sumSlice, args, call, (view_sumSlice a0), slots⟩ 7 #[⟨8, 5, (.load (.inst 3))⟩,
    ⟨9, 2, (.block #[⟨10, 7, (.bitcast false (.inst 8))⟩,
    ⟨11, 7, (.bitcast false (.inst 5))⟩,
    ⟨12, 8, (.cmp .lt (.inst 10) (.inst 11))⟩,
    ⟨13, 6, (.condBr (.inst 12) #[⟨14, 1, (.sliceElemVal (.inst 0) (.inst 8))⟩,
    ⟨28, 2, (.dbg (some "x") (some (.inst 14)))⟩,
    ⟨29, 2, (.line 3)⟩,
    ⟨15, 1, (.load (.inst 1))⟩,
    ⟨30, 2, (.line 3)⟩,
    ⟨16, 1, (.arith .add .checked (.inst 15) (.inst 14))⟩,
    ⟨17, 2, (.store (.inst 1) (.inst 16))⟩,
    ⟨31, 2, (.line 3)⟩,
    ⟨32, 2, (.dbg none none)⟩,
    ⟨18, 6, (.br 9 .void)⟩] #[⟨19, 6, (.br 6 .void)⟩])⟩])⟩,
    ⟨20, 5, (.arith .add .unchecked (.inst 8) (.int 5 (1 : Int)))⟩,
    ⟨21, 2, (.store (.inst 3) (.inst 20))⟩,
    ⟨22, 6, (.repeat 7)⟩] env).run (Frame.setCell (Frame.setCell st 1 (some (Value.int false 32 s.t))) 3 (some (Value.int false 64 s.local3)))).run m =
      (fun r => (mapRes enc_sumSlice (fun s : Slices.sumSliceLocals => (Frame.setCell (Frame.setCell st 1 (some (Value.int false 32 s.t))) 3 (some (Value.int false 64 s.local3)))) r, m)) <$> (Zig.loop (Slices.sumSlice.loop7 a0 x5) Slices.sumSlice.again7).run s := by
  unfold execLoop
  exact loop_comm_pure _ _ (Exit.again 7) Slices.sumSlice.again7 enc_sumSlice (fun s : Slices.sumSliceLocals => (Frame.setCell (Frame.setCell st 1 (some (Value.int false 32 s.t))) 3 (some (Value.int false 64 s.local3))))
    (fun s m => sumSlice_loop7_body call a0 p0 hs0 args slots env st x5 h0 h5 h1 h3 s m)
    (by intro e; cases e <;> rfl) s m

theorem sumSlice_loop7_exits (a0 : Array (BitVec 32)) (p0 : Zig.Slice) (hs0 : a0.size = p0.len.toNat) (x5 : BitVec 64) (s : Slices.sumSliceLocals) (r : Slices.sumSliceExit × Slices.sumSliceLocals)
    (hr : ((Zig.loop (Slices.sumSlice.loop7 a0 x5) Slices.sumSlice.again7).run s).run = some (.ok r)) :
    Exit.again 7 (enc_sumSlice r.1) = false ∧ exitOk [6] [] (enc_sumSlice r.1) = true := by
  let env : Env := (Env.set (Env.set (Env.set (Env.set (fun _ => none) 0 0 (Value.slice p0)) 5 5 (Value.int false 64 x5)) 1 3 (.cell 1 3 [])) 3 4 (.cell 3 4 []))
  exact ok_transfer_pure (F := fun s : Slices.sumSliceLocals => (Frame.setCell (Frame.setCell ({} : Frame) 1 (some (Value.int false 32 s.t))) 3 (some (Value.int false 64 s.local3))))
    (fun m => sumSlice_loop7_comm (fun _ _ => StateT.lift stuck) a0 p0 hs0 [] [] env {} x5 (by simp [env, Env.set]) (by simp [env, Env.set]) (by simp [env, Env.set]) (by simp [env, Env.set]) s m)
    (execLoop_ok _ 7 _ env [6] [] (by simp [wfBody, wfInst, wfCases])) r hr

theorem sumSlice_loop7 (call : Oracle) (a0 : Array (BitVec 32)) (args : List Value) (slots : List (InstId × Zig.Ptr)) (env : Env) (st : Frame) (B : Array Inst)
    (hB : B = #[⟨8, 5, (.load (.inst 3))⟩,
    ⟨9, 2, (.block #[⟨10, 7, (.bitcast false (.inst 8))⟩,
    ⟨11, 7, (.bitcast false (.inst 5))⟩,
    ⟨12, 8, (.cmp .lt (.inst 10) (.inst 11))⟩,
    ⟨13, 6, (.condBr (.inst 12) #[⟨14, 1, (.sliceElemVal (.inst 0) (.inst 8))⟩,
    ⟨28, 2, (.dbg (some "x") (some (.inst 14)))⟩,
    ⟨29, 2, (.line 3)⟩,
    ⟨15, 1, (.load (.inst 1))⟩,
    ⟨30, 2, (.line 3)⟩,
    ⟨16, 1, (.arith .add .checked (.inst 15) (.inst 14))⟩,
    ⟨17, 2, (.store (.inst 1) (.inst 16))⟩,
    ⟨31, 2, (.line 3)⟩,
    ⟨32, 2, (.dbg none none)⟩,
    ⟨18, 6, (.br 9 .void)⟩] #[⟨19, 6, (.br 6 .void)⟩])⟩])⟩,
    ⟨20, 5, (.arith .add .unchecked (.inst 8) (.int 5 (1 : Int)))⟩,
    ⟨21, 2, (.store (.inst 3) (.inst 20))⟩,
    ⟨22, 6, (.repeat 7)⟩])
    (h0 : env 0 = some (0, Value.slice (Value.toSlice (env.val 0)))) (h5 : env 5 = some (5, (Value.int false 64 (Value.toBV 64 (env.val 5))))) (h1 : env 1 = some (3, .cell 1 3 [])) (h3 : env 3 = some (4, .cell 3 4 [])) (hs0 : a0.size = (Value.toSlice (env.val 0)).len.toNat)
    (hc1 : st.cells 1 = some (Value.int false 32 (Value.toBV 32 (st.cell 1)))) (hc3 : st.cells 3 = some (Value.int false 64 (Value.toBV 64 (st.cell 3)))) :
    (execLoop ⟨program, air_sumSlice, args, call, (view_sumSlice a0), slots⟩ 7 B env).run st =
      StateT.lift (mapRes enc_sumSlice (fun s : Slices.sumSliceLocals => (Frame.setCell (Frame.setCell st 1 (some (Value.int false 32 s.t))) 3 (some (Value.int false 64 s.local3)))) <$>
        (Zig.loop (Slices.sumSlice.loop7 a0 (Value.toBV 64 (env.val 5))) Slices.sumSlice.again7).run { (default : Slices.sumSliceLocals) with t := (Value.toBV 32 (st.cell 1)), local3 := (Value.toBV 64 (st.cell 3)) }) := by
  subst hB
  have e : (Frame.setCell (Frame.setCell st 1 (some (Value.int false 32 { (default : Slices.sumSliceLocals) with t := (Value.toBV 32 (st.cell 1)), local3 := (Value.toBV 64 (st.cell 3)) }.t))) 3 (some (Value.int false 64 { (default : Slices.sumSliceLocals) with t := (Value.toBV 32 (st.cell 1)), local3 := (Value.toBV 64 (st.cell 3)) }.local3))) = st := by
    dsimp only
    rw [Frame.setCell_eq _ _ _ hc1, Frame.setCell_eq _ _ _ hc3]
  conv => lhs; rw [← e]
  apply StateT.ext; intro m
  rw [lift_map_run]
  exact sumSlice_loop7_comm call a0 (Value.toSlice (env.val 0)) hs0 args slots env st (Value.toBV 64 (env.val 5)) h0 h5 h1 h3 { (default : Slices.sumSliceLocals) with t := (Value.toBV 32 (st.cell 1)), local3 := (Value.toBV 64 (st.cell 3)) } m

/-- `slices.sumSlice` run with the items of its slices as a view equals the generated definition. -/
theorem sumSlice_view (call : Oracle) (p0 : Zig.Slice) (a0 : Array (BitVec 32)) (hs0 : a0.size = p0.len.toNat) (m : Zig.Mem) :
    (execFuncV program call (view_sumSlice a0) air_sumSlice [Value.slice p0]).run m =
      (fun v => ((Value.int false 32 v), m)) <$> Slices.sumSlice a0 := by
  conv => rhs; rw [Slices.sumSlice]
  simp (maxSteps := 2000000) only [air_sumSlice_name, air_sumSlice_dialect, air_sumSlice_body, air_sumSlice_types, air_sumSlice_layouts, air_sumSlice_params, air_sumSlice_abiCalls, air_sumSlice_ioModel, air_sem, enc_sumSlice, policy_sumSlice, entry_sumSlice, frame_sumSlice, source_19, execFuncV, view_sumSlice, len_of_size hs0, hs0, sumSlice_loop7, Env.val, Frame.cell]
  all_goals repeat (first
    | with_reducible rfl
    | (refine bind_congr_ok _ _ (fun r hr => sumSlice_loop7_exits a0 p0 hs0 _ _ r hr) ?_
       rintro ⟨e, s⟩ ⟨ha, hk⟩
       cases e <;> simp (config := { failIfUnchanged := false }) (maxSteps := 2000000) only [air_sumSlice_name, air_sumSlice_dialect, air_sumSlice_body, air_sumSlice_types, air_sumSlice_layouts, air_sumSlice_params, air_sumSlice_abiCalls, air_sumSlice_ioModel, air_sem, enc_sumSlice, policy_sumSlice, entry_sumSlice, frame_sumSlice, source_19, execFuncV, view_sumSlice, len_of_size hs0, hs0, sumSlice_loop7, Env.val, Frame.cell, Exit.again, exitOk] at ha hk ⊢)
    | (refine bind_congr fun _ => ?_)
    | (refine ite_congr rfl (fun _ => ?_) fun _ => ?_)
    | rfl)

/-- `slices.sumSlice`, called with the items its caller read (`Zig.readSlice`, from `m`): the AIR
semantics has the generated definition's values and errors, and its memory is `m` up to read
entries of the running thread (`UpToReads`). -/
theorem sumSlice_step (call : Oracle) (p0 : Zig.Slice) (m : Zig.Mem) (hwf : m.ClockWf)
    (a0 : Array (BitVec 32)) (m0 : Zig.Mem)
    (r0 : ((Zig.readSlice (BitVec 32) 4 p0).run m).run = some (.ok (a0, m0))) :
    RelR (fun p q => p.1 = q.1 ∧ UpToReads m p.2 ∧ q.2 = m)
      ((execFunc program call air_sumSlice [Value.slice p0]).run m)
      ((fun v => ((Value.int false 32 v), m)) <$> Slices.sumSlice a0) := by
  obtain ⟨v0, hs0, -⟩ := holds_of_readSlice (f := air_sumSlice) (t := 1) (a := 4)
    (fun x => (Value.int false 32 x)) r0 hwf (fun q al => by simp only [air_sem, source_19])
    (fun size al h => by
      simp only [air_sem, source_19, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      decide)
  rw [← sumSlice_view call p0 a0 hs0 m]
  refine execFunc_view program m air_sumSlice _ call (view_sumSlice a0) viewTy_sumSlice
    (by simp only [roBody, Walk.everyBody, Walk.everyInst, Walk.everyCases, roInst, ViewCall.fits, argAt, air_sem, source_19, view_sumSlice, viewTy_sumSlice,
      List.find?_cons, List.find?_nil, cond_true, cond_false, Option.isSome_some])
    ⟨by simp [Value.noPtr], ?_⟩ policy_sumSlice (GlobalsRo.of_noBlocks (by decide) m)
  intro k items idx t hk ha
  simp only [view_sumSlice] at hk
  split at hk
  · cases hk
    subst_vars
    rw [show argAt air_sumSlice 0 = some (0, 0) from rfl] at ha
    cases ha
    exact ⟨p0, 4, rfl, rfl, v0, by simp [Value.noPtr]⟩
  all_goals cases hk

/-- `slices.sumSlice` at a caller: when its calls answer as `viewGen`, so does the function. -/
theorem sumSlice_call (le : Bool) (call : Oracle)
    (_hcall : ∀ n ∈ ([] : List String), ∀ (m₀ : Zig.Mem) (args : List Value) (m : Zig.Mem), m₀.ClockWf →
      viewReady m₀ n args → UpToReads m₀ m →
      RelLe le (fun p q => p.1 = q.1 ∧ p.1.noPtr = true ∧ UpToReads m₀ p.2 ∧ q.2 = m₀)
        ((call n args).run m) ((viewGen m₀ n args).run m₀)) :
    ∀ (m₀ : Zig.Mem) (args : List Value) (m : Zig.Mem), m₀.ClockWf →
      viewReady m₀ "slices.sumSlice" args → UpToReads m₀ m →
      RelLe le (fun p q => p.1 = q.1 ∧ p.1.noPtr = true ∧ UpToReads m₀ p.2 ∧ q.2 = m₀)
        ((execFunc program call air_sumSlice args).run m) ((viewGen m₀ "slices.sumSlice" args).run m₀) := by
  intro m₀ args m hwf
  by_cases h : typed_sumSlice args = true
  ·
    replace h : argsOk air_sumSlice [0] args = true := h
    obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
    obtain rfl := argsOk_nil h
    replace h0 : valOk (.ptr "slice" true 1) v0 = true := h0
    rw [valOk_slice h0]
    generalize v0.toSlice = p0
    intro hr hm
    simp only [viewReady] at hr
    obtain ⟨a0, r0⟩ := hr _ rfl
    obtain ⟨m0, l0⟩ := readAt_ok r0
    obtain ⟨v0, hs0, -⟩ := holds_of_readSlice (f := air_sumSlice) (t := 1) (a := 4)
      (fun x => (Value.int false 32 x)) l0 hwf (fun q al => by simp only [air_sem, source_19])
      (fun size al h => by
        simp only [air_sem, source_19, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        decide)
    rw [viewGen_sumSlice m₀ p0 a0 r0]
    refine RelLe.answer ?_ (by intro v; first | rfl | (cases v <;> rfl))
    rw [← sumSlice_view (viewGen m₀) p0 a0 hs0 m₀]
    refine execFunc_viewCalls le program air_sumSlice _ call (viewGen m₀) (view_sumSlice a0) viewTy_sumSlice []
      (by simp only [roBody, Walk.everyBody, Walk.everyInst, Walk.everyCases, roInst, ViewCall.fits, argAt, air_sem, source_19, view_sumSlice, viewTy_sumSlice,
          List.find?_cons, List.find?_nil, cond_true, cond_false, Option.isSome_some])
      ⟨by simp [Value.noPtr], ?_⟩ policy_sumSlice (GlobalsRo.of_noBlocks (by decide) m₀) ?_ hm
    ·
      intro k items idx t hk ha
      simp only [view_sumSlice] at hk
      split at hk
      · cases hk
        subst_vars
        rw [show argAt air_sumSlice 0 = some (0, 0) from rfl] at ha
        cases ha
        exact ⟨p0, 4, rfl, rfl, v0, by simp [Value.noPtr]⟩
      all_goals cases hk
    · intro c hc vs m hs hm
      cases hc
  · intro _ _
    simp only [viewGen, h, Bool.false_eq_true, ite_false]
    rw [execFunc]
    split
    · exact absurd ‹_› h
    · exact .inr relR_stuck

theorem sumSlice_answer : ∀ (m₀ : Zig.Mem) (args : List Value) (m : Zig.Mem), m₀.ClockWf →
      viewReady m₀ "slices.sumSlice" args → UpToReads m₀ m →
      RelLe false (fun p q => p.1 = q.1 ∧ p.1.noPtr = true ∧ UpToReads m₀ p.2 ∧ q.2 = m₀)
        ((run program "slices.sumSlice" args).run m) ((viewGen m₀ "slices.sumSlice" args).run m₀) := by
  intro m₀ args m hwf hr hm
  rw [run_of_lookup lookup_sumSlice]
  refine sumSlice_call false (run program) ?_ m₀ args m hwf hr hm
  intro n hn; cases hn

/-- The functions certified through a view of their slices, by fully qualified name. -/
def views : Table := [
  "slices.sumSlice"]

def typed_sumMid (args : List Value) : Bool := argsOk air_sumMid air_sumMid.params.toList args
theorem typed_sumMid_ok (p0 : Zig.Slice) : typed_sumMid [(Value.slice p0)] = true := rfl

def typed_total (args : List Value) : Bool := argsOk air_total air_total.params.toList args
theorem typed_total_ok (p0 : Zig.Ptr) : typed_total [(Value.ptr p0)] = true := rfl

/-- The generated definitions as the answers to the calls of a caller in `Zig.MemM`. A slice argument
of a view function is read (`Zig.readSlice`), as the generated caller reads it. -/
def callGen : Oracle
  | "slices.sumSlice", args =>
    if typed_sumSlice args then (do
      let a0 ← Zig.readSlice (BitVec 32) 4 ((args.getD 0 .void).toSlice)
      StateT.lift ((fun v => (Value.int false 32 v)) <$> Slices.sumSlice a0))
    else StateT.lift stuck
  | "slices.sumMid", args =>
    if typed_sumMid args then ((fun v => (Value.int false 32 v)) <$> Slices.sumMid ((args.getD 0 .void).toSlice))
    else StateT.lift stuck
  | "slices.total", args =>
    if typed_total args then ((fun v => (Value.int false 32 v)) <$> Slices.total ((args.getD 0 .void).toPtr))
    else StateT.lift stuck
  | _, _ => StateT.lift stuck

theorem callGen_sumSlice (p0 : Zig.Slice) :
    callGen "slices.sumSlice" [Value.slice p0] = (do
      let a0 ← Zig.readSlice (BitVec 32) 4 p0
      StateT.lift ((fun v => (Value.int false 32 v)) <$> Slices.sumSlice a0)) := rfl

theorem callGen_sumMid (p0 : Zig.Slice) :
    callGen "slices.sumMid" [(Value.slice p0)] = ((fun v => (Value.int false 32 v)) <$> Slices.sumMid p0) := rfl

theorem callGen_total (p0 : Zig.Ptr) :
    callGen "slices.total" [(Value.ptr p0)] = ((fun v => (Value.int false 32 v)) <$> Slices.total p0) := rfl

/-- `slices.sumSlice` answers its callers as `callGen`. -/
theorem sumSlice_callee : ∀ args, Agrees ReadErr false false (run program "slices.sumSlice" args) (callGen "slices.sumSlice" args) := by
  intro args
  by_cases h : typed_sumSlice args = true
  ·
    replace h : argsOk air_sumSlice [0] args = true := h
    obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
    obtain rfl := argsOk_nil h
    replace h0 : valOk (.ptr "slice" true 1) v0 = true := h0
    rw [valOk_slice h0]
    generalize v0.toSlice = p0
    intro m m' hn
    rw [callGen_sumSlice p0]
    refine RelN.readSlice hn fun a0 m' hn r0 => ?_
    have ha := sumSlice_answer m [Value.slice p0] m hn.left.entries
      (by simp only [viewReady]; exact (fun s h => by cases h; exact ⟨a0, r0⟩)) (UpToReads.refl m)
    rw [viewGen_sumSlice m p0 a0 r0] at ha
    rw [lift_map_run]
    exact RelN.answer (run_congr ..) hn ha
  · simp only [callGen, h, Bool.false_eq_true, ite_false]
    exact agrees_illTyped lookup_sumSlice h

set_option maxHeartbeats 800000 in
/-- `slices.sumMid`: the AIR semantics of the decoded function, with `callGen` answering its calls,
equals the generated definition. -/
theorem sumMid_step (p0 : Zig.Slice) (m : Zig.Mem) :
    (execFunc program callGen air_sumMid [(Value.slice p0)]).run m =
      (fun r => ((Value.int false 32 r.1), r.2)) <$> (Slices.sumMid p0).run m := by
  conv => rhs; rw [Slices.sumMid]
  simp (maxSteps := 2000000) only [air_sumMid, air_sem, policy_sumMid, entry_sumMid, frame_sumMid, source_18, callee_0, callee_4, callee_6, bound_6, typed_sumSlice_ok, callGen]
  all_goals repeat (first
    | with_reducible rfl
    | (rw [checkSliceEnd_of ?bound]; (case bound => simp (config := { failIfUnchanged := false }) only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega); simp only [StateT.run_pure, pure_bind])
    | (rw [checkCopyLen_of ?bound]; (case bound => simp (config := { failIfUnchanged := false }) only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega); simp only [StateT.run_pure, pure_bind])
    | (refine (memcpy_count (by omega) ..).trans ?_)
    | (refine bind_congr_result fun _ h => ?_; first | (with_reducible replace h := add_ok h; simp (config := { failIfUnchanged := false }) only [le_toNat, lt_toNat, eq_toNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h) | (with_reducible replace h := sub_ok h; simp (config := { failIfUnchanged := false }) only [le_toNat, lt_toNat, eq_toNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h))
    | (refine ite_congr rfl (fun h => ?_) fun h => ?_ <;> simp (config := { failIfUnchanged := false }) only [le_toNat, lt_toNat, eq_toNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h)
    | (refine bind_congr fun _ => ?_)
    | (refine ite_congr rfl (fun _ => ?_) fun _ => ?_)
    | rfl)

theorem sumMid_fix (args : List Value) :
    execFunc program callGen air_sumMid args = callGen "slices.sumMid" args := by
  by_cases h : typed_sumMid args = true
  ·
    replace h : argsOk air_sumMid [0] args = true := h
    obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
    obtain rfl := argsOk_nil h
    replace h0 : valOk (.ptr "slice" false 1) v0 = true := h0
    rw [valOk_slice h0]
    refine StateT.ext fun m => ?_
    rw [sumMid_step v0.toSlice, callGen_sumMid]
    simp only [air_sem]
  · simp only [callGen, h, Bool.false_eq_true, ite_false]
    rw [execFunc]
    split
    · exact absurd ‹_› h
    · rfl

theorem sumMid_calls : Walk.everyBody (callsIn (program.fnTargets air_sumMid) (["slices.sumSlice"] : List String)) air_sumMid.body.toList = true := by
  generalize program.fnTargets air_sumMid = targets
  simp only [Walk.everyBody, Walk.everyInst, Walk.everyCases, callsIn, air_sem, air_sumMid, source_18, callee_0, callee_4, callee_6, bound_6]

/-- `slices.sumMid` answers its callers as `callGen`. -/
theorem sumMid_callee : ∀ args, Agrees ReadErr false false (run program "slices.sumMid" args) (callGen "slices.sumMid" args) :=
  agrees_run lookup_sumMid sumMid_calls sumMid_fix (by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    · exact sumSlice_callee
  )

/-- `slices.sumMid`, a caller of a function with a slice parameter: the program
has the generated definition's value or error, and a memory that is the generated one's up to reads of
the running thread (`Sem.Near`); or the generated run ends in the error of a read (`Sem.ReadErr`):
it reads every item of the slice, the program only those that it needs. -/
theorem sumMid_run (p0 : Zig.Slice) (m : Zig.Mem) (hwf : m.ReadsWf) :
    RelN ReadErr false false ((run program "slices.sumMid" [(Value.slice p0)]).run m)
      ((fun r => ((Value.int false 32 r.1), r.2)) <$> (Slices.sumMid p0).run m) := by
  have h := sumMid_callee [(Value.slice p0)] m m (.refl hwf)
  rw [callGen_sumMid p0] at h
  simp only [air_sem] at h
  exact h

/-- `slices.total`: the AIR semantics of the decoded function, with `callGen` answering its calls,
equals the generated definition. -/
theorem total_step (p0 : Zig.Ptr) (m : Zig.Mem) :
    (execFunc program callGen air_total [(Value.ptr p0)]).run m =
      (fun r => ((Value.int false 32 r.1), r.2)) <$> (Slices.total p0).run m := by
  conv => rhs; rw [Slices.total]
  simp (maxSteps := 2000000) only [air_total, air_sem, policy_total, entry_total, frame_total, source_21, callee_6, bound_6, typed_sumSlice_ok, callGen]

theorem total_fix (args : List Value) :
    execFunc program callGen air_total args = callGen "slices.total" args := by
  by_cases h : typed_total args = true
  ·
    replace h : argsOk air_total [0] args = true := h
    obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
    obtain rfl := argsOk_nil h
    replace h0 : valOk (.ptr "one" true 6) v0 = true := h0
    rw [valOk_ptr (hs := by decide) h0]
    refine StateT.ext fun m => ?_
    rw [total_step v0.toPtr, callGen_total]
    simp only [air_sem]
  · simp only [callGen, h, Bool.false_eq_true, ite_false]
    rw [execFunc]
    split
    · exact absurd ‹_› h
    · rfl

theorem total_calls : Walk.everyBody (callsIn (program.fnTargets air_total) (["slices.sumSlice"] : List String)) air_total.body.toList = true := by
  generalize program.fnTargets air_total = targets
  simp only [Walk.everyBody, Walk.everyInst, Walk.everyCases, callsIn, air_sem, air_total, source_21, callee_6, bound_6]

/-- `slices.total` answers its callers as `callGen`. -/
theorem total_callee : ∀ args, Agrees ReadErr false false (run program "slices.total" args) (callGen "slices.total" args) :=
  agrees_run lookup_total total_calls total_fix (by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    · exact sumSlice_callee
  )

/-- `slices.total`, a caller of a function with a slice parameter: the program
has the generated definition's value or error, and a memory that is the generated one's up to reads of
the running thread (`Sem.Near`); or the generated run ends in the error of a read (`Sem.ReadErr`):
it reads every item of the slice, the program only those that it needs. -/
theorem total_run (p0 : Zig.Ptr) (m : Zig.Mem) (hwf : m.ReadsWf) :
    RelN ReadErr false false ((run program "slices.total" [(Value.ptr p0)]).run m)
      ((fun r => ((Value.int false 32 r.1), r.2)) <$> (Slices.total p0).run m) := by
  have h := total_callee [(Value.ptr p0)] m m (.refl hwf)
  rw [callGen_total p0] at h
  simp only [air_sem] at h
  exact h

/-- The functions in `Zig.MemM` that are certified with their calls, by fully qualified name. -/
def callers : Table := [
  "slices.sumMid",
  "slices.total"]

/-! ## The exported functions

`<f>_raw` is the theorem of `<f>` about the function before every Canon rewrite. By function:

* `slices.at` raw: `≼`, up to illegal behaviour before
* `slices.bump` raw: an equality
* `slices.bumpAt` raw: `≼`, up to illegal behaviour before
* `slices.clear` raw: an equality
* `slices.colorName` raw: an equality
* `slices.copy` raw: an equality
* `slices.copyWithin` raw: `⊑`
* `slices.factorial` raw: an equality
* `slices.failName` raw: an equality
* `slices.fill` raw: an equality
* `slices.indexOfScalar` raw: `≼`, up to illegal behaviour before
* `slices.lenOr` raw: `⊑`
* `slices.localArr` raw: `≼`, up to illegal behaviour before
* `slices.prevItem` raw: `≼`, up to illegal behaviour before
* `slices.second` raw: `≼`, up to illegal behaviour before
* `slices.sentinelArr` raw: `≼`, up to illegal behaviour before
* `slices.subZ` raw: `⊑`
* `slices.sumMid` raw: `⊑`
* `slices.sumSlice` raw: an equality
* `slices.sumZ` raw: `≼`, up to illegal behaviour before
* `slices.total` raw: an equality
-/

/-- `slices.at` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_0 : Func :=
  { source_0 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 1, (.arg 1)⟩,
    ⟨2, 3, .alloc⟩,
    ⟨3, 4, (.store (.inst 2) (.inst 0))⟩,
    ⟨4, 5, (.bitcast false (.inst 2))⟩,
    ⟨5, 4, (.line 2)⟩,
    ⟨6, 0, (.load (.inst 4))⟩,
    ⟨7, 6, (.elemPtr (.inst 6) (.inst 1))⟩,
    ⟨8, 2, (.load (.inst 7))⟩,
    ⟨9, 4, (.line 2)⟩,
    ⟨10, 7, (.ret (.inst 8))⟩] }

/-- `slices.bump` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_1 : Func :=
  { source_1 with body :=
    #[⟨0, 1, (.line 2)⟩,
    ⟨1, 0, (.load (.ptrConst 2 0 0))⟩,
    ⟨2, 1, (.line 2)⟩,
    ⟨3, 0, (.arith .add .checked (.inst 1) (.int 0 (1 : Int)))⟩,
    ⟨4, 1, (.store (.ptrConst 2 0 0) (.inst 3))⟩,
    ⟨5, 1, (.line 3)⟩,
    ⟨6, 0, (.load (.ptrConst 2 0 0))⟩,
    ⟨7, 1, (.line 3)⟩,
    ⟨8, 3, (.ret (.inst 6))⟩] }

/-- `slices.bumpAt` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_2 : Func :=
  { source_2 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 1, (.arg 1)⟩,
    ⟨2, 3, .alloc⟩,
    ⟨3, 4, (.store (.inst 2) (.inst 0))⟩,
    ⟨4, 5, (.bitcast false (.inst 2))⟩,
    ⟨5, 4, (.line 2)⟩,
    ⟨6, 0, (.load (.inst 4))⟩,
    ⟨7, 6, (.cmp .lt (.inst 1) (.int 1 (4 : Int)))⟩,
    ⟨10, 4, (.block #[⟨11, 7, (.condBr (.inst 7) #[⟨12, 7, (.br 10 .void)⟩] #[⟨8, 7, (.call (.func "debug.FullPanic((function 'defaultPanic')).outOfBounds" true none) #[(.inst 1), (.int 1 (4 : Int))])⟩,
    ⟨9, 7, .unreach⟩])⟩])⟩,
    ⟨13, 9, (.elemPtr (.inst 6) (.inst 1))⟩,
    ⟨14, 2, (.load (.inst 13))⟩,
    ⟨15, 2, (.arith .add .wrap (.inst 14) (.int 2 (1 : Int)))⟩,
    ⟨16, 4, (.store (.inst 13) (.inst 15))⟩,
    ⟨17, 4, (.line 3)⟩,
    ⟨18, 0, (.load (.inst 4))⟩,
    ⟨19, 9, (.elemPtr (.inst 18) (.int 1 (3 : Int)))⟩,
    ⟨20, 2, (.load (.inst 19))⟩,
    ⟨21, 4, (.line 3)⟩,
    ⟨22, 7, (.ret (.inst 20))⟩] }

/-- `slices.clear` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_3 : Func :=
  { source_3 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 1, (.line 2)⟩,
    ⟨2, 2, (.sliceLen (.inst 0))⟩,
    ⟨3, 1, (.memset (.inst 0) (.undef 3))⟩,
    ⟨4, 4, (.ret .void)⟩] }

/-- `slices.colorName` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_4 : Func :=
  { source_4 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 2, (.line 2)⟩,
    ⟨2, 3, (.isNamedEnum (.inst 0))⟩,
    ⟨5, 2, (.block #[⟨6, 4, (.condBr (.inst 2) #[⟨7, 4, (.br 5 .void)⟩] #[⟨3, 4, (.call (.func "debug.FullPanic((function 'defaultPanic')).invalidEnumValue" true none) #[])⟩,
    ⟨4, 4, .unreach⟩])⟩])⟩,
    ⟨8, 6, (.tagName (.inst 0))⟩,
    ⟨9, 2, (.line 2)⟩,
    ⟨10, 1, (.bitcast false (.inst 8))⟩,
    ⟨11, 4, (.ret (.inst 10))⟩] }

/-- `slices.copy` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_5 : Func :=
  { source_5 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 1, (.arg 1)⟩,
    ⟨2, 2, (.line 2)⟩,
    ⟨3, 3, (.sliceLen (.inst 0))⟩,
    ⟨4, 3, (.sliceLen (.inst 1))⟩,
    ⟨5, 4, (.cmp .eq (.inst 3) (.inst 4))⟩,
    ⟨8, 2, (.block #[⟨9, 5, (.condBr (.inst 5) #[⟨10, 5, (.br 8 .void)⟩] #[⟨6, 5, (.call (.func "debug.FullPanic((function 'defaultPanic')).copyLenMismatch" true none) #[])⟩,
    ⟨7, 5, .unreach⟩])⟩])⟩,
    ⟨11, 7, (.slicePtr (.inst 1))⟩,
    ⟨12, 8, (.slicePtr (.inst 0))⟩,
    ⟨13, 7, (.ptrAdd false (.inst 11) (.inst 3))⟩,
    ⟨14, 8, (.ptrAdd false (.inst 12) (.inst 3))⟩,
    ⟨15, 4, (.cmp .ge (.inst 12) (.inst 13))⟩,
    ⟨16, 4, (.cmp .ge (.inst 11) (.inst 14))⟩,
    ⟨17, 4, (.bit .or (.inst 15) (.inst 16))⟩,
    ⟨20, 2, (.block #[⟨21, 5, (.condBr (.inst 17) #[⟨22, 5, (.br 20 .void)⟩] #[⟨18, 5, (.call (.func "debug.FullPanic((function 'defaultPanic')).memcpyAlias" true none) #[])⟩,
    ⟨19, 5, .unreach⟩])⟩])⟩,
    ⟨23, 2, (.memcpy false (.inst 0) (.inst 11))⟩,
    ⟨24, 5, (.ret .void)⟩] }

/-- `slices.copyWithin` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_6 : Func :=
  { source_6 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 1, (.arg 1)⟩,
    ⟨2, 1, (.arg 2)⟩,
    ⟨3, 1, (.arg 3)⟩,
    ⟨4, 3, .alloc⟩,
    ⟨5, 2, (.store (.inst 4) (.inst 0))⟩,
    ⟨6, 4, (.bitcast false (.inst 4))⟩,
    ⟨7, 2, (.line 2)⟩,
    ⟨8, 0, (.load (.inst 6))⟩,
    ⟨9, 5, (.slicePtr (.inst 8))⟩,
    ⟨10, 5, (.ptrAdd false (.inst 9) (.inst 1))⟩,
    ⟨11, 1, (.arith .add .unchecked (.inst 1) (.inst 3))⟩,
    ⟨12, 1, (.sliceLen (.inst 8))⟩,
    ⟨13, 6, (.cmp .le (.inst 11) (.inst 12))⟩,
    ⟨16, 2, (.block #[⟨17, 7, (.condBr (.inst 13) #[⟨18, 7, (.br 16 .void)⟩] #[⟨14, 7, (.call (.func "debug.FullPanic((function 'defaultPanic')).outOfBounds" true none) #[(.inst 11), (.inst 12)])⟩,
    ⟨15, 7, .unreach⟩])⟩])⟩,
    ⟨19, 0, (.slice (.inst 10) (.inst 3))⟩,
    ⟨20, 2, (.line 2)⟩,
    ⟨21, 0, (.load (.inst 6))⟩,
    ⟨22, 5, (.slicePtr (.inst 21))⟩,
    ⟨23, 5, (.ptrAdd false (.inst 22) (.inst 2))⟩,
    ⟨24, 1, (.arith .add .unchecked (.inst 2) (.inst 3))⟩,
    ⟨25, 1, (.sliceLen (.inst 21))⟩,
    ⟨26, 6, (.cmp .le (.inst 24) (.inst 25))⟩,
    ⟨29, 2, (.block #[⟨30, 7, (.condBr (.inst 26) #[⟨31, 7, (.br 29 .void)⟩] #[⟨27, 7, (.call (.func "debug.FullPanic((function 'defaultPanic')).outOfBounds" true none) #[(.inst 24), (.inst 25)])⟩,
    ⟨28, 7, .unreach⟩])⟩])⟩,
    ⟨32, 0, (.slice (.inst 23) (.inst 3))⟩,
    ⟨33, 1, (.sliceLen (.inst 19))⟩,
    ⟨34, 1, (.sliceLen (.inst 32))⟩,
    ⟨35, 6, (.cmp .eq (.inst 33) (.inst 34))⟩,
    ⟨38, 2, (.block #[⟨39, 7, (.condBr (.inst 35) #[⟨40, 7, (.br 38 .void)⟩] #[⟨36, 7, (.call (.func "debug.FullPanic((function 'defaultPanic')).copyLenMismatch" true none) #[])⟩,
    ⟨37, 7, .unreach⟩])⟩])⟩,
    ⟨41, 5, (.slicePtr (.inst 32))⟩,
    ⟨42, 2, (.memcpy true (.inst 19) (.inst 41))⟩,
    ⟨43, 7, (.ret .void)⟩] }

/-- `slices.factorial` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_7 : Func :=
  { source_7 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 2, (.line 2)⟩,
    ⟨2, 3, (.cmp .lt (.inst 0) (.int 0 (8 : Int)))⟩,
    ⟨5, 2, (.block #[⟨6, 4, (.condBr (.inst 2) #[⟨7, 4, (.br 5 .void)⟩] #[⟨3, 4, (.call (.func "debug.FullPanic((function 'defaultPanic')).outOfBounds" true none) #[(.inst 0), (.int 0 (8 : Int))])⟩,
    ⟨4, 4, .unreach⟩])⟩])⟩,
    ⟨8, 1, (.arrayElemVal (.agg 6 #[(.int 1 (1 : Int)), (.int 1 (1 : Int)), (.int 1 (2 : Int)), (.int 1 (6 : Int)), (.int 1 (24 : Int)), (.int 1 (120 : Int)), (.int 1 (720 : Int)), (.int 1 (5040 : Int))]) (.inst 0))⟩,
    ⟨9, 2, (.line 2)⟩,
    ⟨10, 4, (.ret (.inst 8))⟩] }

/-- `slices.failName` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_8 : Func :=
  { source_8 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 2, (.line 2)⟩,
    ⟨2, 3, (.block #[⟨3, 2, (.line 2)⟩,
    ⟨4, 4, (.cmp .eq (.inst 0) (.int 0 (0 : Int)))⟩,
    ⟨7, 5, (.condBr (.inst 4) #[⟨5, 5, (.br 2 (.err 3 "Empty"))⟩] #[⟨6, 5, (.br 2 (.err 3 "TooLong"))⟩])⟩])⟩,
    ⟨8, 2, (.dbg (some "e") (some (.inst 2)))⟩,
    ⟨9, 2, (.line 3)⟩,
    ⟨10, 6, (.bitcast false (.inst 2))⟩,
    ⟨11, 7, (.errorName (.inst 10))⟩,
    ⟨12, 2, (.line 3)⟩,
    ⟨13, 1, (.bitcast false (.inst 11))⟩,
    ⟨14, 5, (.ret (.inst 13))⟩] }

/-- `slices.fill` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_9 : Func :=
  { source_9 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 1, (.arg 1)⟩,
    ⟨2, 2, (.line 2)⟩,
    ⟨3, 3, (.sliceLen (.inst 0))⟩,
    ⟨4, 2, (.memset (.inst 0) (.inst 1))⟩,
    ⟨5, 4, (.ret .void)⟩] }

/-- `slices.indexOfScalar` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_10 : Func :=
  { source_10 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 2, .alloc⟩,
    ⟨2, 3, (.store (.inst 1) (.int 4 (0 : Int)))⟩,
    ⟨3, 3, (.line 2)⟩,
    ⟨4, 3, (.block #[⟨5, 5, (.loop #[⟨6, 4, (.load (.inst 1))⟩,
    ⟨7, 3, (.block #[⟨8, 6, (.bitcast false (.inst 6))⟩,
    ⟨9, 7, (.cmp .lt (.inst 8) (.int 6 (12 : Int)))⟩,
    ⟨26, 5, (.condBr (.inst 9) #[⟨10, 8, (.elemPtr (.ptrConst 9 0 0) (.inst 6))⟩,
    ⟨11, 0, (.load (.inst 10))⟩,
    ⟨12, 3, (.dbg (some "x") (some (.inst 11)))⟩,
    ⟨13, 3, (.dbg (some "i") (some (.inst 6)))⟩,
    ⟨14, 3, (.line 3)⟩,
    ⟨15, 3, (.block #[⟨16, 7, (.cmp .eq (.inst 11) (.inst 0))⟩,
    ⟨21, 5, (.condBr (.inst 16) #[⟨17, 3, (.line 3)⟩,
    ⟨18, 1, (.wrapOptional (.inst 6))⟩,
    ⟨19, 5, (.ret (.inst 18))⟩] #[⟨20, 5, (.br 15 .void)⟩])⟩])⟩,
    ⟨22, 3, (.line 4)⟩,
    ⟨23, 3, (.dbg none none)⟩,
    ⟨24, 5, (.br 7 .void)⟩] #[⟨25, 5, (.br 4 .void)⟩])⟩])⟩,
    ⟨27, 4, (.arith .add .unchecked (.inst 6) (.int 4 (1 : Int)))⟩,
    ⟨28, 3, (.store (.inst 1) (.inst 27))⟩,
    ⟨29, 5, (.repeat 5)⟩])⟩])⟩,
    ⟨30, 3, (.line 5)⟩,
    ⟨31, 5, (.ret (.optNull 1))⟩] }

/-- `slices.lenOr` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_11 : Func :=
  { source_11 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 2, (.line 2)⟩,
    ⟨2, 1, (.block #[⟨3, 3, (.isNonNull (.inst 0))⟩,
    ⟨14, 4, (.condBr (.inst 3) #[⟨4, 5, (.optPayload (.inst 0))⟩,
    ⟨5, 6, .alloc⟩,
    ⟨6, 2, (.store (.inst 5) (.inst 4))⟩,
    ⟨7, 7, (.bitcast false (.inst 5))⟩,
    ⟨8, 2, (.dbg (some "x") (some (.inst 4)))⟩,
    ⟨9, 2, (.line 2)⟩,
    ⟨10, 8, (.sliceFieldPtr true (.inst 7))⟩,
    ⟨11, 1, (.load (.inst 10))⟩,
    ⟨12, 4, (.br 2 (.inst 11))⟩] #[⟨13, 4, (.br 2 (.int 1 (0 : Int)))⟩])⟩])⟩,
    ⟨15, 2, (.line 2)⟩,
    ⟨16, 4, (.ret (.inst 2))⟩] }

/-- `slices.localArr` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_12 : Func :=
  { source_12 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 2, (.line 2)⟩,
    ⟨2, 3, .alloc⟩,
    ⟨3, 2, (.store (.inst 2) (.agg 4 #[(.int 1 (1 : Int)), (.int 1 (2 : Int)), (.int 1 (3 : Int)), (.int 1 (4 : Int))]))⟩,
    ⟨5, 2, (.dbg (some "a") (some (.inst 2)))⟩,
    ⟨6, 2, (.line 3)⟩,
    ⟨7, 0, (.div .rem (.inst 0) (.int 0 (4 : Int)))⟩,
    ⟨8, 2, (.line 3)⟩,
    ⟨9, 5, (.cmp .lt (.inst 7) (.int 0 (4 : Int)))⟩,
    ⟨12, 2, (.block #[⟨13, 6, (.condBr (.inst 9) #[⟨14, 6, (.br 12 .void)⟩] #[⟨10, 6, (.call (.func "debug.FullPanic((function 'defaultPanic')).outOfBounds" true none) #[(.inst 7), (.int 0 (4 : Int))])⟩,
    ⟨11, 6, .unreach⟩])⟩])⟩,
    ⟨15, 8, (.elemPtr (.inst 2) (.inst 7))⟩,
    ⟨16, 1, (.load (.inst 15))⟩,
    ⟨17, 2, (.line 3)⟩,
    ⟨18, 1, (.arith .add .checked (.inst 16) (.int 1 (1 : Int)))⟩,
    ⟨19, 2, (.store (.inst 15) (.inst 18))⟩,
    ⟨20, 2, (.line 4)⟩,
    ⟨21, 8, (.elemPtr (.inst 2) (.int 0 (0 : Int)))⟩,
    ⟨22, 1, (.load (.inst 21))⟩,
    ⟨23, 2, (.line 4)⟩,
    ⟨24, 8, (.elemPtr (.inst 2) (.int 0 (3 : Int)))⟩,
    ⟨25, 1, (.load (.inst 24))⟩,
    ⟨26, 2, (.line 4)⟩,
    ⟨27, 1, (.arith .add .checked (.inst 22) (.inst 25))⟩,
    ⟨28, 2, (.line 4)⟩,
    ⟨29, 6, (.ret (.inst 27))⟩] }

/-- `slices.prevItem` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_13 : Func :=
  { source_13 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 2, (.line 2)⟩,
    ⟨2, 0, (.ptrAdd false (.inst 0) (.int 3 (2 : Int)))⟩,
    ⟨3, 2, (.dbg (some "q") (some (.inst 2)))⟩,
    ⟨4, 2, (.line 3)⟩,
    ⟨5, 0, (.ptrAdd true (.inst 2) (.int 3 (1 : Int)))⟩,
    ⟨6, 4, .alloc⟩,
    ⟨7, 2, (.store (.inst 6) (.inst 5))⟩,
    ⟨8, 5, (.bitcast false (.inst 6))⟩,
    ⟨9, 2, (.line 3)⟩,
    ⟨10, 0, (.load (.inst 8))⟩,
    ⟨11, 6, (.elemPtr (.inst 10) (.int 3 (0 : Int)))⟩,
    ⟨12, 1, (.load (.inst 11))⟩,
    ⟨13, 2, (.line 3)⟩,
    ⟨14, 7, (.ret (.inst 12))⟩] }

/-- `slices.reverse` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_14 : Func :=
  { source_14 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 2, .alloc⟩,
    ⟨2, 1, (.store (.inst 1) (.inst 0))⟩,
    ⟨3, 3, (.bitcast false (.inst 1))⟩,
    ⟨4, 1, (.line 2)⟩,
    ⟨5, 1, (.block #[⟨6, 1, (.line 2)⟩,
    ⟨7, 4, (.sliceFieldPtr true (.inst 3))⟩,
    ⟨8, 5, (.load (.inst 7))⟩,
    ⟨9, 6, (.bitcast false (.inst 8))⟩,
    ⟨10, 7, (.cmp .eq (.inst 9) (.int 6 (0 : Int)))⟩,
    ⟨14, 8, (.condBr (.inst 10) #[⟨11, 1, (.line 2)⟩,
    ⟨12, 8, (.ret .void)⟩] #[⟨13, 8, (.br 5 .void)⟩])⟩])⟩,
    ⟨15, 1, (.line 3)⟩,
    ⟨16, 9, .alloc⟩,
    ⟨17, 1, (.store (.inst 16) (.int 5 (0 : Int)))⟩,
    ⟨18, 1, (.dbg (some "i") (some (.inst 16)))⟩,
    ⟨19, 1, (.line 4)⟩,
    ⟨20, 9, .alloc⟩,
    ⟨21, 1, (.line 4)⟩,
    ⟨22, 4, (.sliceFieldPtr true (.inst 3))⟩,
    ⟨23, 5, (.load (.inst 22))⟩,
    ⟨24, 1, (.line 4)⟩,
    ⟨25, 5, (.arith .sub .checked (.inst 23) (.int 5 (1 : Int)))⟩,
    ⟨26, 1, (.store (.inst 20) (.inst 25))⟩,
    ⟨27, 1, (.dbg (some "j") (some (.inst 20)))⟩,
    ⟨28, 1, (.block #[⟨29, 8, (.loop #[⟨30, 1, (.block #[⟨31, 1, (.line 5)⟩,
    ⟨32, 5, (.load (.inst 16))⟩,
    ⟨33, 5, (.load (.inst 20))⟩,
    ⟨34, 6, (.bitcast false (.inst 32))⟩,
    ⟨35, 6, (.bitcast false (.inst 33))⟩,
    ⟨36, 7, (.cmp .lt (.inst 34) (.inst 35))⟩,
    ⟨108, 8, (.condBr (.inst 36) #[⟨37, 1, (.block #[⟨38, 1, (.line 9)⟩,
    ⟨39, 5, (.load (.inst 16))⟩,
    ⟨40, 1, (.line 9)⟩,
    ⟨41, 0, (.load (.inst 3))⟩,
    ⟨42, 5, (.sliceLen (.inst 41))⟩,
    ⟨43, 7, (.cmp .lt (.inst 39) (.inst 42))⟩,
    ⟨46, 1, (.block #[⟨47, 8, (.condBr (.inst 43) #[⟨48, 8, (.br 46 .void)⟩] #[⟨44, 8, (.call (.func "debug.FullPanic((function 'defaultPanic')).outOfBounds" true none) #[(.inst 39), (.inst 42)])⟩,
    ⟨45, 8, .unreach⟩])⟩])⟩,
    ⟨49, 11, (.elemPtr (.inst 41) (.inst 39))⟩,
    ⟨50, 12, (.load (.inst 49))⟩,
    ⟨51, 1, (.dbg (some "t") (some (.inst 50)))⟩,
    ⟨52, 1, (.line 10)⟩,
    ⟨53, 5, (.load (.inst 16))⟩,
    ⟨54, 1, (.line 10)⟩,
    ⟨55, 0, (.load (.inst 3))⟩,
    ⟨56, 5, (.sliceLen (.inst 55))⟩,
    ⟨57, 7, (.cmp .lt (.inst 53) (.inst 56))⟩,
    ⟨60, 1, (.block #[⟨61, 8, (.condBr (.inst 57) #[⟨62, 8, (.br 60 .void)⟩] #[⟨58, 8, (.call (.func "debug.FullPanic((function 'defaultPanic')).outOfBounds" true none) #[(.inst 53), (.inst 56)])⟩,
    ⟨59, 8, .unreach⟩])⟩])⟩,
    ⟨63, 11, (.elemPtr (.inst 55) (.inst 53))⟩,
    ⟨64, 5, (.load (.inst 20))⟩,
    ⟨65, 1, (.line 10)⟩,
    ⟨66, 0, (.load (.inst 3))⟩,
    ⟨67, 5, (.sliceLen (.inst 66))⟩,
    ⟨68, 7, (.cmp .lt (.inst 64) (.inst 67))⟩,
    ⟨71, 1, (.block #[⟨72, 8, (.condBr (.inst 68) #[⟨73, 8, (.br 71 .void)⟩] #[⟨69, 8, (.call (.func "debug.FullPanic((function 'defaultPanic')).outOfBounds" true none) #[(.inst 64), (.inst 67)])⟩,
    ⟨70, 8, .unreach⟩])⟩])⟩,
    ⟨74, 11, (.elemPtr (.inst 66) (.inst 64))⟩,
    ⟨75, 12, (.load (.inst 74))⟩,
    ⟨76, 1, (.store (.inst 63) (.inst 75))⟩,
    ⟨77, 1, (.line 11)⟩,
    ⟨78, 5, (.load (.inst 20))⟩,
    ⟨79, 1, (.line 11)⟩,
    ⟨80, 0, (.load (.inst 3))⟩,
    ⟨81, 5, (.sliceLen (.inst 80))⟩,
    ⟨82, 7, (.cmp .lt (.inst 78) (.inst 81))⟩,
    ⟨85, 1, (.block #[⟨86, 8, (.condBr (.inst 82) #[⟨87, 8, (.br 85 .void)⟩] #[⟨83, 8, (.call (.func "debug.FullPanic((function 'defaultPanic')).outOfBounds" true none) #[(.inst 78), (.inst 81)])⟩,
    ⟨84, 8, .unreach⟩])⟩])⟩,
    ⟨88, 11, (.elemPtr (.inst 80) (.inst 78))⟩,
    ⟨89, 1, (.store (.inst 88) (.inst 50))⟩,
    ⟨90, 1, (.line 12)⟩,
    ⟨91, 1, (.dbg none none)⟩,
    ⟨92, 8, (.br 37 .void)⟩])⟩,
    ⟨93, 1, (.line 5)⟩,
    ⟨95, 1, (.line 6)⟩,
    ⟨96, 5, (.load (.inst 16))⟩,
    ⟨97, 1, (.line 6)⟩,
    ⟨98, 5, (.arith .add .checked (.inst 96) (.int 5 (1 : Int)))⟩,
    ⟨99, 1, (.store (.inst 16) (.inst 98))⟩,
    ⟨100, 1, (.line 7)⟩,
    ⟨101, 5, (.load (.inst 20))⟩,
    ⟨102, 1, (.line 7)⟩,
    ⟨103, 5, (.arith .sub .checked (.inst 101) (.int 5 (1 : Int)))⟩,
    ⟨104, 1, (.store (.inst 20) (.inst 103))⟩,
    ⟨106, 8, (.br 30 .void)⟩] #[⟨107, 8, (.br 28 .void)⟩])⟩])⟩,
    ⟨109, 8, (.repeat 29)⟩])⟩])⟩,
    ⟨110, 8, (.ret .void)⟩] }

/-- `slices.second` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_15 : Func :=
  { source_15 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 2, (.line 2)⟩,
    ⟨2, 0, (.ptrAdd false (.inst 0) (.int 3 (1 : Int)))⟩,
    ⟨3, 4, .alloc⟩,
    ⟨4, 2, (.store (.inst 3) (.inst 2))⟩,
    ⟨5, 5, (.bitcast false (.inst 3))⟩,
    ⟨6, 2, (.line 2)⟩,
    ⟨7, 0, (.load (.inst 5))⟩,
    ⟨8, 6, (.elemPtr (.inst 7) (.int 3 (0 : Int)))⟩,
    ⟨9, 1, (.load (.inst 8))⟩,
    ⟨10, 2, (.line 2)⟩,
    ⟨11, 7, (.ret (.inst 9))⟩] }

/-- `slices.sentinelArr` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_16 : Func :=
  { source_16 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 2, (.line 2)⟩,
    ⟨2, 3, .alloc⟩,
    ⟨3, 4, (.fieldPtr (.inst 2) 0)⟩,
    ⟨4, 5, (.elemPtr (.inst 3) (.int 0 (0 : Int)))⟩,
    ⟨5, 2, (.line 2)⟩,
    ⟨6, 1, (.trunc (.inst 0))⟩,
    ⟨7, 2, (.store (.inst 4) (.inst 6))⟩,
    ⟨8, 5, (.elemPtr (.inst 3) (.int 0 (1 : Int)))⟩,
    ⟨9, 2, (.store (.inst 8) (.int 1 (2 : Int)))⟩,
    ⟨10, 5, (.elemPtr (.inst 3) (.int 0 (2 : Int)))⟩,
    ⟨11, 2, (.store (.inst 10) (.int 1 (3 : Int)))⟩,
    ⟨12, 5, (.elemPtr (.inst 3) (.int 0 (3 : Int)))⟩,
    ⟨13, 2, (.store (.inst 12) (.int 1 (0 : Int)))⟩,
    ⟨14, 5, (.fieldPtr (.inst 2) 1)⟩,
    ⟨15, 2, (.store (.inst 14) (.int 1 (7 : Int)))⟩,
    ⟨16, 2, (.dbg (some "x") (some (.inst 2)))⟩,
    ⟨17, 2, (.line 3)⟩,
    ⟨18, 2, (.dbg (some "p") (some (.inst 2)))⟩,
    ⟨19, 2, (.line 4)⟩,
    ⟨20, 6, (.load (.inst 2))⟩,
    ⟨21, 3, .alloc⟩,
    ⟨22, 2, (.store (.inst 21) (.inst 20))⟩,
    ⟨23, 7, (.bitcast false (.inst 21))⟩,
    ⟨24, 2, (.dbg (some "y") (some (.inst 20)))⟩,
    ⟨25, 2, (.line 5)⟩,
    ⟨26, 2, (.dbg (some "lit") (some (.agg 8 #[(.int 1 (120 : Int)), (.int 1 (121 : Int)), (.int 1 (122 : Int)), (.int 1 (0 : Int))])))⟩,
    ⟨27, 2, (.line 6)⟩,
    ⟨28, 9, (.fieldPtr (.inst 23) 0)⟩,
    ⟨29, 2, (.line 6)⟩,
    ⟨30, 10, (.cmp .le (.inst 0) (.int 0 (3 : Int)))⟩,
    ⟨33, 2, (.block #[⟨34, 11, (.condBr (.inst 30) #[⟨35, 11, (.br 33 .void)⟩] #[⟨31, 11, (.call (.func "debug.FullPanic((function 'defaultPanic')).outOfBounds" true none) #[(.inst 0), (.int 0 (3 : Int))])⟩,
    ⟨32, 11, .unreach⟩])⟩])⟩,
    ⟨36, 13, (.elemPtr (.inst 28) (.inst 0))⟩,
    ⟨37, 1, (.load (.inst 36))⟩,
    ⟨38, 2, (.line 6)⟩,
    ⟨39, 10, (.cmp .le (.inst 0) (.int 0 (3 : Int)))⟩,
    ⟨42, 2, (.block #[⟨43, 11, (.condBr (.inst 39) #[⟨44, 11, (.br 42 .void)⟩] #[⟨40, 11, (.call (.func "debug.FullPanic((function 'defaultPanic')).outOfBounds" true none) #[(.inst 0), (.int 0 (3 : Int))])⟩,
    ⟨41, 11, .unreach⟩])⟩])⟩,
    ⟨45, 1, (.arrayElemVal (.agg 8 #[(.int 1 (120 : Int)), (.int 1 (121 : Int)), (.int 1 (122 : Int)), (.int 1 (0 : Int))]) (.inst 0))⟩,
    ⟨46, 1, (.arith .add .wrap (.inst 37) (.inst 45))⟩,
    ⟨47, 2, (.line 6)⟩,
    ⟨48, 13, (.fieldPtr (.inst 23) 1)⟩,
    ⟨49, 1, (.load (.inst 48))⟩,
    ⟨50, 1, (.arith .add .wrap (.inst 46) (.inst 49))⟩,
    ⟨51, 2, (.line 6)⟩,
    ⟨52, 11, (.ret (.inst 50))⟩] }

/-- `slices.subZ` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_17 : Func :=
  { source_17 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 1, (.arg 1)⟩,
    ⟨2, 1, (.arg 2)⟩,
    ⟨3, 3, .alloc⟩,
    ⟨4, 4, (.store (.inst 3) (.inst 0))⟩,
    ⟨5, 5, (.bitcast false (.inst 3))⟩,
    ⟨6, 4, (.line 2)⟩,
    ⟨7, 0, (.load (.inst 5))⟩,
    ⟨8, 6, (.slicePtr (.inst 7))⟩,
    ⟨9, 6, (.ptrAdd false (.inst 8) (.inst 1))⟩,
    ⟨10, 7, (.cmp .le (.inst 1) (.inst 2))⟩,
    ⟨13, 4, (.block #[⟨14, 8, (.condBr (.inst 10) #[⟨15, 8, (.br 13 .void)⟩] #[⟨11, 8, (.call (.func "debug.FullPanic((function 'defaultPanic')).startGreaterThanEnd" true none) #[(.inst 1), (.inst 2)])⟩,
    ⟨12, 8, .unreach⟩])⟩])⟩,
    ⟨16, 1, (.arith .sub .unchecked (.inst 2) (.inst 1))⟩,
    ⟨17, 1, (.sliceLen (.inst 7))⟩,
    ⟨18, 1, (.arith .add .checked (.inst 2) (.int 1 (1 : Int)))⟩,
    ⟨19, 7, (.cmp .le (.inst 18) (.inst 17))⟩,
    ⟨22, 4, (.block #[⟨23, 8, (.condBr (.inst 19) #[⟨24, 8, (.br 22 .void)⟩] #[⟨20, 8, (.call (.func "debug.FullPanic((function 'defaultPanic')).outOfBounds" true none) #[(.inst 18), (.inst 17)])⟩,
    ⟨21, 8, .unreach⟩])⟩])⟩,
    ⟨25, 2, (.slice (.inst 9) (.inst 16))⟩,
    ⟨26, 10, (.sliceElemVal (.inst 25) (.inst 16))⟩,
    ⟨27, 7, (.cmp .eq (.int 10 (0 : Int)) (.inst 26))⟩,
    ⟨32, 4, (.block #[⟨33, 8, (.condBr (.inst 27) #[⟨34, 8, (.br 32 .void)⟩] #[⟨30, 8, (.call (.func "debug.FullPanic((function 'defaultPanic')).sentinelMismatch__anon_1459dd027f9d" true none) #[(.int 10 (0 : Int)), (.inst 26)])⟩,
    ⟨31, 8, .unreach⟩])⟩])⟩,
    ⟨35, 4, (.line 2)⟩,
    ⟨36, 8, (.ret (.inst 25))⟩] }

/-- `slices.sumMid` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_18 : Func :=
  { source_18 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 2, .alloc⟩,
    ⟨2, 3, (.store (.inst 1) (.inst 0))⟩,
    ⟨3, 4, (.bitcast false (.inst 1))⟩,
    ⟨4, 3, (.line 2)⟩,
    ⟨5, 5, (.sliceFieldPtr true (.inst 3))⟩,
    ⟨6, 6, (.load (.inst 5))⟩,
    ⟨7, 3, (.line 2)⟩,
    ⟨8, 6, (.arith .sub .checked (.inst 6) (.int 6 (1 : Int)))⟩,
    ⟨9, 3, (.line 2)⟩,
    ⟨10, 0, (.load (.inst 3))⟩,
    ⟨11, 7, (.slicePtr (.inst 10))⟩,
    ⟨12, 7, (.ptrAdd false (.inst 11) (.int 6 (1 : Int)))⟩,
    ⟨13, 8, (.cmp .le (.int 6 (1 : Int)) (.inst 8))⟩,
    ⟨16, 3, (.block #[⟨17, 9, (.condBr (.inst 13) #[⟨18, 9, (.br 16 .void)⟩] #[⟨14, 9, (.call (.func "debug.FullPanic((function 'defaultPanic')).startGreaterThanEnd" true none) #[(.int 6 (1 : Int)), (.inst 8)])⟩,
    ⟨15, 9, .unreach⟩])⟩])⟩,
    ⟨19, 6, (.arith .sub .unchecked (.inst 8) (.int 6 (1 : Int)))⟩,
    ⟨20, 6, (.sliceLen (.inst 10))⟩,
    ⟨21, 8, (.cmp .le (.inst 8) (.inst 20))⟩,
    ⟨24, 3, (.block #[⟨25, 9, (.condBr (.inst 21) #[⟨26, 9, (.br 24 .void)⟩] #[⟨22, 9, (.call (.func "debug.FullPanic((function 'defaultPanic')).outOfBounds" true none) #[(.inst 8), (.inst 20)])⟩,
    ⟨23, 9, .unreach⟩])⟩])⟩,
    ⟨27, 0, (.slice (.inst 12) (.inst 19))⟩,
    ⟨28, 11, (.bitcast false (.inst 27))⟩,
    ⟨29, 3, (.line 2)⟩,
    ⟨30, 1, (.call (.func "slices.sumSlice" false none) #[(.inst 28)])⟩,
    ⟨31, 3, (.line 2)⟩,
    ⟨32, 9, (.ret (.inst 30))⟩] }

/-- `slices.sumSlice` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_19 : Func :=
  { source_19 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 2, (.line 2)⟩,
    ⟨2, 3, .alloc⟩,
    ⟨3, 2, (.store (.inst 2) (.int 1 (0 : Int)))⟩,
    ⟨4, 2, (.dbg (some "t") (some (.inst 2)))⟩,
    ⟨5, 4, .alloc⟩,
    ⟨6, 2, (.store (.inst 5) (.int 5 (0 : Int)))⟩,
    ⟨7, 2, (.line 3)⟩,
    ⟨8, 5, (.sliceLen (.inst 0))⟩,
    ⟨9, 2, (.block #[⟨10, 6, (.loop #[⟨11, 5, (.load (.inst 5))⟩,
    ⟨12, 2, (.block #[⟨13, 7, (.bitcast false (.inst 11))⟩,
    ⟨14, 7, (.bitcast false (.inst 8))⟩,
    ⟨15, 8, (.cmp .lt (.inst 13) (.inst 14))⟩,
    ⟨27, 6, (.condBr (.inst 15) #[⟨16, 1, (.sliceElemVal (.inst 0) (.inst 11))⟩,
    ⟨17, 2, (.dbg (some "x") (some (.inst 16)))⟩,
    ⟨18, 2, (.line 3)⟩,
    ⟨19, 1, (.load (.inst 2))⟩,
    ⟨20, 2, (.line 3)⟩,
    ⟨21, 1, (.arith .add .checked (.inst 19) (.inst 16))⟩,
    ⟨22, 2, (.store (.inst 2) (.inst 21))⟩,
    ⟨23, 2, (.line 3)⟩,
    ⟨24, 2, (.dbg none none)⟩,
    ⟨25, 6, (.br 12 .void)⟩] #[⟨26, 6, (.br 9 .void)⟩])⟩])⟩,
    ⟨28, 5, (.arith .add .unchecked (.inst 11) (.int 5 (1 : Int)))⟩,
    ⟨29, 2, (.store (.inst 5) (.inst 28))⟩,
    ⟨30, 6, (.repeat 10)⟩])⟩])⟩,
    ⟨31, 2, (.line 4)⟩,
    ⟨32, 1, (.load (.inst 2))⟩,
    ⟨33, 2, (.line 4)⟩,
    ⟨34, 6, (.ret (.inst 32))⟩] }

/-- `slices.sumZ` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_20 : Func :=
  { source_20 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 2, .alloc⟩,
    ⟨2, 3, (.store (.inst 1) (.inst 0))⟩,
    ⟨3, 4, (.bitcast false (.inst 1))⟩,
    ⟨4, 3, (.line 2)⟩,
    ⟨5, 5, .alloc⟩,
    ⟨6, 3, (.store (.inst 5) (.int 1 (0 : Int)))⟩,
    ⟨7, 3, (.dbg (some "sum") (some (.inst 5)))⟩,
    ⟨8, 3, (.line 3)⟩,
    ⟨9, 6, .alloc⟩,
    ⟨10, 3, (.store (.inst 9) (.int 7 (0 : Int)))⟩,
    ⟨11, 3, (.dbg (some "i") (some (.inst 9)))⟩,
    ⟨12, 3, (.block #[⟨13, 8, (.loop #[⟨14, 3, (.block #[⟨15, 3, (.line 4)⟩,
    ⟨16, 7, (.load (.inst 9))⟩,
    ⟨17, 3, (.line 4)⟩,
    ⟨18, 0, (.load (.inst 3))⟩,
    ⟨19, 9, (.elemPtr (.inst 18) (.inst 16))⟩,
    ⟨20, 10, (.load (.inst 19))⟩,
    ⟨21, 11, (.cmp .ne (.inst 20) (.int 10 (0 : Int)))⟩,
    ⟨44, 8, (.condBr (.inst 21) #[⟨23, 3, (.line 4)⟩,
    ⟨24, 1, (.load (.inst 5))⟩,
    ⟨25, 7, (.load (.inst 9))⟩,
    ⟨26, 3, (.line 4)⟩,
    ⟨27, 0, (.load (.inst 3))⟩,
    ⟨28, 9, (.elemPtr (.inst 27) (.inst 25))⟩,
    ⟨29, 10, (.load (.inst 28))⟩,
    ⟨30, 1, (.intCast false (.inst 29))⟩,
    ⟨31, 3, (.line 4)⟩,
    ⟨32, 1, (.arith .add .checked (.inst 24) (.inst 30))⟩,
    ⟨33, 3, (.store (.inst 5) (.inst 32))⟩,
    ⟨34, 3, (.line 4)⟩,
    ⟨35, 3, (.dbg none none)⟩,
    ⟨37, 3, (.line 4)⟩,
    ⟨38, 7, (.load (.inst 9))⟩,
    ⟨39, 3, (.line 4)⟩,
    ⟨40, 7, (.arith .add .checked (.inst 38) (.int 7 (1 : Int)))⟩,
    ⟨41, 3, (.store (.inst 9) (.inst 40))⟩,
    ⟨42, 8, (.br 14 .void)⟩] #[⟨43, 8, (.br 12 .void)⟩])⟩])⟩,
    ⟨45, 8, (.repeat 13)⟩])⟩])⟩,
    ⟨46, 3, (.line 5)⟩,
    ⟨47, 1, (.load (.inst 5))⟩,
    ⟨48, 3, (.line 5)⟩,
    ⟨49, 8, (.ret (.inst 47))⟩] }

/-- `slices.total` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_21 : Func :=
  { source_21 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 2, (.line 2)⟩,
    ⟨2, 3, (.arrayToSlice (.inst 0))⟩,
    ⟨3, 2, (.line 2)⟩,
    ⟨4, 1, (.call (.func "slices.sumSlice" false none) #[(.inst 2)])⟩,
    ⟨5, 2, (.line 2)⟩,
    ⟨6, 5, (.ret (.inst 4))⟩] }

/-- The exported program. -/
def rawProgram : Program := { program with funcs := #[raw_0, raw_1, raw_2, raw_3, raw_4, raw_5, raw_6, raw_7, raw_8, raw_9, raw_10, raw_11, raw_12, raw_13, raw_14, raw_15, raw_16, raw_17, raw_18, raw_19, raw_20, raw_21] }

instance : Models rawProgram := .empty rfl

/-- The two programs differ in the bodies of their functions only. -/
theorem rawShells : program.funcs.toList.map shell = rawProgram.funcs.toList.map shell := rfl

theorem rawAlike : Alike rawProgram program :=
  .of_shells rawShells rfl (.inl rfl)

/-- The steps from `raw_0` to `source_0`. -/
def rawSteps_0 : List Step := [(.copies [2, 3, 4, 6]), (.drop [] [(7, .pair false)] (.node (.node (.node .nil 0 0 .nil) 1 1 (.node .nil 5 4 .nil)) 7 6 (.node (.node .nil 8 2 .nil) 9 4 (.node .nil 10 7 .nil)))), (.rename (.node (.node .nil 0 0 (.node .nil 1 1 .nil)) 5 4 (.node (.node .nil 8 2 .nil) 9 5 (.node .nil 10 3 .nil))) (.node (.node .nil 0 0 (.node .nil 1 1 .nil)) 2 8 (.node (.node .nil 3 10 .nil) 4 5 (.node .nil 5 9 .nil))) 6)]

/-- The steps from `raw_1` to `source_1`. -/
def rawSteps_1 : List Step := [(.rename (.node (.node (.node .nil 0 5 .nil) 1 0 (.node .nil 2 6 (.node .nil 3 1 .nil))) 4 2 (.node (.node .nil 5 7 .nil) 6 3 (.node .nil 7 8 (.node .nil 8 4 .nil)))) (.node (.node (.node .nil 0 1 .nil) 1 3 (.node .nil 2 4 (.node .nil 3 6 .nil))) 4 8 (.node (.node .nil 5 0 .nil) 6 2 (.node .nil 7 5 (.node .nil 8 7 .nil)))) 9)]

/-- The steps from `raw_2` to `source_2`. -/
def rawSteps_2 : List Step := [(.copies [2, 3, 4, 6, 18]), (.drop [] [(19, .pair false)] (.node (.node (.node (.node .nil 0 0 .nil) 1 1 (.node .nil 5 4 .nil)) 7 6 (.node (.node .nil 8 7 .nil) 9 7 (.node .nil 10 4 (.node .nil 11 7 .nil)))) 12 7 (.node (.node (.node .nil 13 9 .nil) 14 2 (.node .nil 15 2 (.node .nil 16 4 .nil))) 17 4 (.node (.node .nil 19 9 .nil) 20 2 (.node .nil 21 4 (.node .nil 22 7 .nil)))))), (.rename (.node (.node (.node (.node .nil 0 0 .nil) 1 1 (.node .nil 5 14 .nil)) 7 2 (.node (.node .nil 8 6 .nil) 9 7 (.node .nil 10 3 (.node .nil 11 4 .nil)))) 12 5 (.node (.node (.node .nil 13 8 .nil) 14 9 (.node .nil 15 10 .nil)) 16 11 (.node (.node .nil 17 15 .nil) 20 12 (.node .nil 21 16 (.node .nil 22 13 .nil))))) (.node (.node (.node (.node .nil 0 0 .nil) 1 1 (.node .nil 2 7 .nil)) 3 10 (.node (.node .nil 4 11 .nil) 5 12 (.node .nil 6 8 (.node .nil 7 9 .nil)))) 8 13 (.node (.node (.node .nil 9 14 .nil) 10 15 (.node .nil 11 16 .nil)) 12 20 (.node (.node .nil 13 22 .nil) 14 5 (.node .nil 15 17 (.node .nil 16 21 .nil))))) 17)]

/-- The steps from `raw_3` to `source_3`. -/
def rawSteps_3 : List Step := [(.rename (.node (.node .nil 0 0 (.node .nil 1 4 .nil)) 2 1 (.node .nil 3 2 (.node .nil 4 3 .nil))) (.node (.node .nil 0 0 (.node .nil 1 2 .nil)) 2 3 (.node .nil 3 4 (.node .nil 4 1 .nil))) 5)]

/-- The steps from `raw_4` to `source_4`. -/
def rawSteps_4 : List Step := [(.rename (.node (.node (.node .nil 0 0 (.node .nil 1 10 .nil)) 2 1 (.node .nil 3 5 (.node .nil 4 6 .nil))) 5 2 (.node (.node .nil 6 3 (.node .nil 7 4 .nil)) 8 7 (.node (.node .nil 9 11 .nil) 10 8 (.node .nil 11 9 .nil)))) (.node (.node (.node .nil 0 0 (.node .nil 1 2 .nil)) 2 5 (.node .nil 3 6 (.node .nil 4 7 .nil))) 5 3 (.node (.node .nil 6 4 (.node .nil 7 8 .nil)) 8 10 (.node (.node .nil 9 11 .nil) 10 1 (.node .nil 11 9 .nil)))) 12)]

/-- The steps from `raw_5` to `source_5`. -/
def rawSteps_5 : List Step := [.boolOps, (.rename (.node (.node (.node (.node .nil 0 0 (.node .nil 1 1 .nil)) 2 24 (.node .nil 3 2 (.node .nil 4 3 .nil))) 5 4 (.node (.node .nil 6 8 (.node .nil 7 9 .nil)) 8 5 (.node (.node .nil 9 6 .nil) 10 7 (.node .nil 11 10 .nil)))) 12 11 (.node (.node (.node .nil 13 12 (.node .nil 14 13 .nil)) 15 14 (.node .nil 16 15 (.node .nil 17 16 .nil))) 18 20 (.node (.node .nil 19 21 (.node .nil 20 17 .nil)) 21 18 (.node (.node .nil 22 19 .nil) 23 22 (.node .nil 24 23 .nil))))) (.node (.node (.node (.node .nil 0 0 (.node .nil 1 1 .nil)) 2 3 (.node .nil 3 4 (.node .nil 4 5 .nil))) 5 8 (.node (.node .nil 6 9 (.node .nil 7 10 .nil)) 8 6 (.node (.node .nil 9 7 .nil) 10 11 (.node .nil 11 12 .nil)))) 12 13 (.node (.node (.node .nil 13 14 (.node .nil 14 15 .nil)) 15 16 (.node .nil 16 17 (.node .nil 17 20 .nil))) 18 21 (.node (.node .nil 19 22 (.node .nil 20 18 .nil)) 21 19 (.node (.node .nil 22 23 .nil) 23 24 (.node .nil 24 2 .nil))))) 25)]

/-- The steps from `raw_6` to `source_6`. -/
def rawSteps_6 : List Step := [(.copies [4, 5, 6, 8, 21]), (.rename (.node (.node (.node (.node (.node .nil 0 0 .nil) 1 1 (.node .nil 2 2 (.node .nil 3 3 .nil))) 7 37 (.node (.node .nil 9 4 .nil) 10 5 (.node .nil 11 6 (.node .nil 12 7 .nil)))) 13 8 (.node (.node (.node .nil 14 12 .nil) 15 13 (.node .nil 16 9 (.node .nil 17 10 .nil))) 18 11 (.node (.node .nil 19 14 .nil) 20 38 (.node .nil 22 15 (.node .nil 23 16 .nil))))) 24 17 (.node (.node (.node (.node .nil 25 18 .nil) 26 19 (.node .nil 27 23 (.node .nil 28 24 .nil))) 29 20 (.node (.node .nil 30 21 .nil) 31 22 (.node .nil 32 25 (.node .nil 33 26 .nil)))) 34 27 (.node (.node (.node .nil 35 28 .nil) 36 32 (.node .nil 37 33 (.node .nil 38 29 .nil))) 39 30 (.node (.node .nil 40 31 .nil) 41 34 (.node .nil 42 35 (.node .nil 43 36 .nil)))))) (.node (.node (.node (.node (.node .nil 0 0 .nil) 1 1 (.node .nil 2 2 (.node .nil 3 3 .nil))) 4 9 (.node (.node .nil 5 10 .nil) 6 11 (.node .nil 7 12 (.node .nil 8 13 .nil)))) 9 16 (.node (.node (.node .nil 10 17 .nil) 11 18 (.node .nil 12 14 (.node .nil 13 15 .nil))) 14 19 (.node (.node .nil 15 22 .nil) 16 23 (.node .nil 17 24 (.node .nil 18 25 .nil))))) 19 26 (.node (.node (.node (.node .nil 20 29 .nil) 21 30 (.node .nil 22 31 (.node .nil 23 27 .nil))) 24 28 (.node (.node .nil 25 32 .nil) 26 33 (.node .nil 27 34 (.node .nil 28 35 .nil)))) 29 38 (.node (.node (.node .nil 30 39 .nil) 31 40 (.node .nil 32 36 (.node .nil 33 37 .nil))) 34 41 (.node (.node .nil 35 42 .nil) 36 43 (.node .nil 37 7 (.node .nil 38 20 .nil)))))) 39)]

/-- The steps from `raw_7` to `source_7`. -/
def rawSteps_7 : List Step := [(.rename (.node (.node (.node .nil 0 0 (.node .nil 1 9 .nil)) 2 1 (.node .nil 3 5 (.node .nil 4 6 .nil))) 5 2 (.node (.node .nil 6 3 (.node .nil 7 4 .nil)) 8 7 (.node .nil 9 10 (.node .nil 10 8 .nil)))) (.node (.node (.node .nil 0 0 (.node .nil 1 2 .nil)) 2 5 (.node .nil 3 6 (.node .nil 4 7 .nil))) 5 3 (.node (.node .nil 6 4 (.node .nil 7 8 .nil)) 8 10 (.node .nil 9 1 (.node .nil 10 9 .nil)))) 11)]

/-- The steps from `raw_8` to `source_8`. -/
def rawSteps_8 : List Step := [(.rename (.node (.node (.node (.node .nil 0 0 .nil) 1 10 (.node .nil 2 1 .nil)) 3 11 (.node (.node .nil 4 2 .nil) 5 4 (.node .nil 6 5 .nil))) 7 3 (.node (.node (.node .nil 8 12 .nil) 9 13 (.node .nil 10 6 .nil)) 11 7 (.node (.node .nil 12 14 .nil) 13 8 (.node .nil 14 9 .nil)))) (.node (.node (.node (.node .nil 0 0 .nil) 1 2 (.node .nil 2 4 .nil)) 3 7 (.node (.node .nil 4 5 .nil) 5 6 (.node .nil 6 10 .nil))) 7 11 (.node (.node (.node .nil 8 13 .nil) 9 14 (.node .nil 10 1 .nil)) 11 3 (.node (.node .nil 12 8 .nil) 13 9 (.node .nil 14 12 .nil)))) 15)]

/-- The steps from `raw_9` to `source_9`. -/
def rawSteps_9 : List Step := [(.rename (.node (.node .nil 0 0 (.node .nil 1 1 .nil)) 2 5 (.node (.node .nil 3 2 .nil) 4 3 (.node .nil 5 4 .nil))) (.node (.node .nil 0 0 (.node .nil 1 1 .nil)) 2 3 (.node (.node .nil 3 4 .nil) 4 5 (.node .nil 5 2 .nil))) 6)]

/-- The steps from `raw_10` to `source_10`. -/
def rawSteps_10 : List Step := [(.drop [] [(10, .pair false)] (.node (.node (.node (.node (.node .nil 0 0 .nil) 1 2 (.node .nil 2 3 .nil)) 3 3 (.node (.node .nil 4 3 .nil) 5 5 (.node .nil 6 4 .nil))) 7 3 (.node (.node (.node .nil 8 6 .nil) 9 7 (.node .nil 10 8 .nil)) 11 0 (.node (.node .nil 12 3 .nil) 13 3 (.node .nil 14 3 .nil)))) 15 3 (.node (.node (.node (.node .nil 16 7 .nil) 17 3 (.node .nil 18 1 .nil)) 19 5 (.node (.node .nil 20 5 .nil) 21 5 (.node .nil 22 3 .nil))) 23 3 (.node (.node (.node .nil 24 5 .nil) 25 5 (.node .nil 26 5 .nil)) 27 4 (.node (.node .nil 28 3 .nil) 29 5 (.node .nil 30 3 (.node .nil 31 5 .nil))))))), (.rename (.node (.node (.node (.node (.node .nil 0 0 .nil) 1 1 (.node .nil 2 2 .nil)) 3 23 (.node (.node .nil 4 3 .nil) 5 4 (.node .nil 6 5 .nil))) 7 6 (.node (.node (.node .nil 8 7 .nil) 9 8 (.node .nil 11 10 .nil)) 12 24 (.node (.node .nil 13 25 .nil) 14 26 (.node .nil 15 11 .nil)))) 16 12 (.node (.node (.node (.node .nil 17 27 .nil) 18 14 (.node .nil 19 15 .nil)) 20 16 (.node (.node .nil 21 13 .nil) 22 28 (.node .nil 23 29 .nil))) 24 17 (.node (.node (.node .nil 25 18 .nil) 26 9 (.node .nil 27 19 .nil)) 28 20 (.node (.node .nil 29 21 .nil) 30 30 (.node .nil 31 22 .nil))))) (.node (.node (.node (.node (.node .nil 0 0 .nil) 1 1 (.node .nil 2 2 .nil)) 3 4 (.node (.node .nil 4 5 .nil) 5 6 (.node .nil 6 7 .nil))) 7 8 (.node (.node (.node .nil 8 9 .nil) 9 26 (.node .nil 10 11 .nil)) 11 15 (.node (.node .nil 12 16 .nil) 13 21 (.node .nil 14 18 .nil)))) 15 19 (.node (.node (.node (.node .nil 16 20 .nil) 17 24 (.node .nil 18 25 .nil)) 19 27 (.node (.node .nil 20 28 .nil) 21 29 (.node .nil 22 31 .nil))) 23 3 (.node (.node (.node .nil 24 12 .nil) 25 13 (.node .nil 26 14 .nil)) 27 17 (.node (.node .nil 28 22 .nil) 29 23 (.node .nil 30 30 .nil))))) 31)]

/-- The steps from `raw_11` to `source_11`. -/
def rawSteps_11 : List Step := [(.copies [5, 6, 7, 11]), (.rename (.node (.node (.node .nil 0 0 (.node .nil 1 9 .nil)) 2 1 (.node (.node .nil 3 2 .nil) 4 4 (.node .nil 8 10 .nil))) 9 11 (.node (.node .nil 10 5 (.node .nil 12 6 .nil)) 13 7 (.node (.node .nil 14 3 .nil) 15 12 (.node .nil 16 8 .nil)))) (.node (.node (.node .nil 0 0 (.node .nil 1 2 .nil)) 2 3 (.node (.node .nil 3 14 .nil) 4 4 (.node .nil 5 10 .nil))) 6 12 (.node (.node .nil 7 13 (.node .nil 8 16 .nil)) 9 1 (.node (.node .nil 10 8 .nil) 11 9 (.node .nil 12 15 .nil)))) 13)]

/-- The steps from `raw_12` to `source_12`. -/
def rawSteps_12 : List Step := [(.drop [] [(21, .pair false), (24, .pair false)] (.node (.node (.node (.node .nil 0 0 (.node .nil 1 2 .nil)) 2 3 (.node (.node .nil 3 2 .nil) 5 2 (.node .nil 6 2 .nil))) 7 0 (.node (.node (.node .nil 8 2 .nil) 9 5 (.node .nil 10 6 .nil)) 11 6 (.node (.node .nil 12 2 .nil) 13 6 (.node .nil 14 6 .nil)))) 15 8 (.node (.node (.node .nil 16 1 (.node .nil 17 2 .nil)) 18 1 (.node (.node .nil 19 2 .nil) 20 2 (.node .nil 21 8 .nil))) 22 1 (.node (.node (.node .nil 23 2 .nil) 24 8 (.node .nil 25 1 .nil)) 26 2 (.node (.node .nil 27 1 .nil) 28 2 (.node .nil 29 6 .nil)))))), (.rename (.node (.node (.node (.node .nil 0 0 (.node .nil 1 18 .nil)) 2 1 (.node (.node .nil 3 2 .nil) 5 19 (.node .nil 6 20 .nil))) 7 3 (.node (.node .nil 8 21 (.node .nil 9 4 .nil)) 10 8 (.node (.node .nil 11 9 .nil) 12 5 (.node .nil 13 6 .nil)))) 14 7 (.node (.node (.node .nil 15 10 (.node .nil 16 11 .nil)) 17 22 (.node (.node .nil 18 12 .nil) 19 13 (.node .nil 20 23 .nil))) 22 14 (.node (.node .nil 23 24 (.node .nil 25 15 .nil)) 26 25 (.node (.node .nil 27 16 .nil) 28 26 (.node .nil 29 17 .nil))))) (.node (.node (.node (.node .nil 0 0 (.node .nil 1 2 .nil)) 2 3 (.node (.node .nil 3 7 .nil) 4 9 (.node .nil 5 12 .nil))) 6 13 (.node (.node .nil 7 14 (.node .nil 8 10 .nil)) 9 11 (.node (.node .nil 10 15 .nil) 11 16 (.node .nil 12 18 .nil)))) 13 19 (.node (.node (.node .nil 14 22 (.node .nil 15 25 .nil)) 16 27 (.node (.node .nil 17 29 .nil) 18 1 (.node .nil 19 5 .nil))) 20 6 (.node (.node .nil 21 8 (.node .nil 22 17 .nil)) 23 20 (.node (.node .nil 24 23 .nil) 25 26 (.node .nil 26 28 .nil))))) 27)]

/-- The steps from `raw_13` to `source_13`. -/
def rawSteps_13 : List Step := [(.copies [6, 7, 8, 10]), (.drop [] [(11, .pair false)] (.node (.node (.node .nil 0 0 (.node .nil 1 2 .nil)) 2 0 (.node .nil 3 2 (.node .nil 4 2 .nil))) 5 0 (.node (.node .nil 9 2 (.node .nil 11 6 .nil)) 12 1 (.node .nil 13 2 (.node .nil 14 7 .nil))))), (.rename (.node (.node (.node .nil 0 0 .nil) 1 5 (.node .nil 2 1 (.node .nil 3 6 .nil))) 4 7 (.node (.node .nil 5 2 (.node .nil 9 8 .nil)) 12 3 (.node .nil 13 9 (.node .nil 14 4 .nil)))) (.node (.node (.node .nil 0 0 .nil) 1 2 (.node .nil 2 5 (.node .nil 3 12 .nil))) 4 14 (.node (.node .nil 5 1 (.node .nil 6 3 .nil)) 7 4 (.node .nil 8 9 (.node .nil 9 13 .nil)))) 10)]

/-- The steps from `raw_15` to `source_15`. -/
def rawSteps_15 : List Step := [(.copies [3, 4, 5, 7]), (.drop [] [(8, .pair false)] (.node (.node (.node .nil 0 0 .nil) 1 2 (.node .nil 2 0 .nil)) 6 2 (.node (.node .nil 8 6 .nil) 9 1 (.node .nil 10 2 (.node .nil 11 7 .nil))))), (.rename (.node (.node (.node .nil 0 0 .nil) 1 4 (.node .nil 2 1 .nil)) 6 5 (.node (.node .nil 9 2 .nil) 10 6 (.node .nil 11 3 .nil))) (.node (.node (.node .nil 0 0 .nil) 1 2 (.node .nil 2 9 .nil)) 3 11 (.node (.node .nil 4 1 .nil) 5 6 (.node .nil 6 10 .nil))) 7)]

/-- The steps from `raw_16` to `source_16`. -/
def rawSteps_16 : List Step := [(.drop [] [(36, .pair false)] (.node (.node (.node (.node (.node .nil 0 0 (.node .nil 1 2 .nil)) 2 3 (.node .nil 3 4 (.node .nil 4 5 .nil))) 5 2 (.node (.node .nil 6 1 (.node .nil 7 2 .nil)) 8 5 (.node (.node .nil 9 2 .nil) 10 5 (.node .nil 11 2 .nil)))) 12 5 (.node (.node (.node .nil 13 2 (.node .nil 14 5 .nil)) 15 2 (.node (.node .nil 16 2 .nil) 17 2 (.node .nil 18 2 .nil))) 19 2 (.node (.node .nil 20 6 (.node .nil 21 3 .nil)) 22 2 (.node (.node .nil 23 7 .nil) 24 2 (.node .nil 25 2 .nil))))) 26 2 (.node (.node (.node (.node .nil 27 2 (.node .nil 28 9 .nil)) 29 2 (.node .nil 30 10 (.node .nil 31 11 .nil))) 32 11 (.node (.node .nil 33 2 (.node .nil 34 11 .nil)) 35 11 (.node (.node .nil 36 13 .nil) 37 1 (.node .nil 38 2 .nil)))) 39 10 (.node (.node (.node .nil 40 11 (.node .nil 41 11 .nil)) 42 2 (.node (.node .nil 43 11 .nil) 44 11 (.node .nil 45 1 .nil))) 46 1 (.node (.node .nil 47 2 (.node .nil 48 13 .nil)) 49 1 (.node (.node .nil 50 1 .nil) 51 2 (.node .nil 52 11 .nil))))))), (.dupTyped [39, 42, 43, 44, 40, 41] (.node (.node (.node (.node (.node .nil 0 0 (.node .nil 1 2 .nil)) 2 3 (.node .nil 3 4 (.node .nil 4 5 .nil))) 5 2 (.node (.node .nil 6 1 (.node .nil 7 2 .nil)) 8 5 (.node (.node .nil 9 2 .nil) 10 5 (.node .nil 11 2 .nil)))) 12 5 (.node (.node (.node .nil 13 2 (.node .nil 14 5 .nil)) 15 2 (.node .nil 16 2 (.node .nil 17 2 .nil))) 18 2 (.node (.node .nil 19 2 (.node .nil 20 6 .nil)) 21 3 (.node (.node .nil 22 2 .nil) 23 7 (.node .nil 24 2 .nil))))) 25 2 (.node (.node (.node (.node .nil 26 2 (.node .nil 27 2 .nil)) 28 9 (.node .nil 29 2 (.node .nil 30 10 .nil))) 31 11 (.node (.node .nil 32 11 (.node .nil 33 2 .nil)) 34 11 (.node (.node .nil 35 11 .nil) 37 1 (.node .nil 38 2 .nil)))) 39 10 (.node (.node (.node .nil 40 11 (.node .nil 41 11 .nil)) 42 2 (.node (.node .nil 43 11 .nil) 44 11 (.node .nil 45 1 .nil))) 46 1 (.node (.node .nil 47 2 (.node .nil 48 13 .nil)) 49 1 (.node (.node .nil 50 1 .nil) 51 2 (.node .nil 52 11 .nil))))))), (.rename (.node (.node (.node (.node (.node .nil 0 0 .nil) 1 32 (.node .nil 2 1 (.node .nil 3 2 .nil))) 4 3 (.node (.node .nil 5 33 (.node .nil 6 4 .nil)) 7 5 (.node .nil 8 6 (.node .nil 9 7 .nil)))) 10 8 (.node (.node (.node .nil 11 9 (.node .nil 12 10 .nil)) 13 11 (.node .nil 14 12 (.node .nil 15 13 .nil))) 16 34 (.node (.node .nil 17 35 (.node .nil 18 36 .nil)) 19 37 (.node .nil 20 14 (.node .nil 21 15 .nil))))) 22 16 (.node (.node (.node (.node .nil 23 17 (.node .nil 24 38 .nil)) 25 39 (.node .nil 26 40 (.node .nil 27 41 .nil))) 28 18 (.node (.node .nil 29 42 (.node .nil 30 19 .nil)) 31 23 (.node .nil 32 24 (.node .nil 33 20 .nil)))) 34 21 (.node (.node (.node .nil 35 22 (.node .nil 37 25 .nil)) 38 43 (.node .nil 45 26 (.node .nil 46 27 .nil))) 47 44 (.node (.node .nil 48 28 (.node .nil 49 29 .nil)) 50 30 (.node .nil 51 45 (.node .nil 52 31 .nil)))))) (.node (.node (.node (.node (.node .nil 0 0 .nil) 1 2 (.node .nil 2 3 (.node .nil 3 4 .nil))) 4 6 (.node (.node .nil 5 7 (.node .nil 6 8 .nil)) 7 9 (.node .nil 8 10 (.node .nil 9 11 .nil)))) 10 12 (.node (.node (.node .nil 11 13 (.node .nil 12 14 .nil)) 13 15 (.node .nil 14 20 (.node .nil 15 21 .nil))) 16 22 (.node (.node .nil 17 23 (.node .nil 18 28 .nil)) 19 30 (.node .nil 20 33 (.node .nil 21 34 .nil))))) 22 35 (.node (.node (.node (.node .nil 23 31 (.node .nil 24 32 .nil)) 25 37 (.node .nil 26 45 (.node .nil 27 46 .nil))) 28 48 (.node (.node .nil 29 49 (.node .nil 30 50 .nil)) 31 52 (.node .nil 32 1 (.node .nil 33 5 .nil)))) 34 16 (.node (.node (.node .nil 35 17 (.node .nil 36 18 .nil)) 37 19 (.node .nil 38 24 (.node .nil 39 25 .nil))) 40 26 (.node (.node .nil 41 27 (.node .nil 42 29 .nil)) 43 38 (.node .nil 44 47 (.node .nil 45 51 .nil)))))) 46)]

/-- The steps from `raw_17` to `source_17`. -/
def rawSteps_17 : List Step := [(.copies [3, 4, 5, 7]), (.rename (.node (.node (.node (.node (.node .nil 0 0 .nil) 1 1 (.node .nil 2 2 .nil)) 6 29 (.node (.node .nil 8 3 .nil) 9 4 (.node .nil 10 5 .nil))) 11 9 (.node (.node (.node .nil 12 10 .nil) 13 6 (.node .nil 14 7 .nil)) 15 8 (.node (.node .nil 16 11 .nil) 17 12 (.node .nil 18 13 .nil)))) 19 14 (.node (.node (.node (.node .nil 20 18 .nil) 21 19 (.node .nil 22 15 .nil)) 23 16 (.node (.node .nil 24 17 .nil) 25 20 (.node .nil 26 21 .nil))) 27 22 (.node (.node (.node .nil 30 26 .nil) 31 27 (.node .nil 32 23 .nil)) 33 24 (.node (.node .nil 34 25 .nil) 35 30 (.node .nil 36 28 .nil))))) (.node (.node (.node (.node (.node .nil 0 0 .nil) 1 1 (.node .nil 2 2 .nil)) 3 8 (.node (.node .nil 4 9 .nil) 5 10 (.node .nil 6 13 .nil))) 7 14 (.node (.node (.node .nil 8 15 .nil) 9 11 (.node .nil 10 12 .nil)) 11 16 (.node (.node .nil 12 17 .nil) 13 18 (.node .nil 14 19 .nil)))) 15 22 (.node (.node (.node (.node .nil 16 23 .nil) 17 24 (.node .nil 18 20 .nil)) 19 21 (.node (.node .nil 20 25 .nil) 21 26 (.node .nil 22 27 .nil))) 23 32 (.node (.node (.node .nil 24 33 .nil) 25 34 (.node .nil 26 30 .nil)) 27 31 (.node (.node .nil 28 36 .nil) 29 6 (.node .nil 30 35 .nil))))) 31)]

/-- The steps from `raw_18` to `source_18`. -/
def rawSteps_18 : List Step := [(.copies [1, 2, 3, 6, 10]), (.rename (.node (.node (.node (.node .nil 0 0 (.node .nil 4 23 .nil)) 5 1 (.node (.node .nil 7 24 .nil) 8 2 (.node .nil 9 25 .nil))) 11 3 (.node (.node .nil 12 4 (.node .nil 13 5 .nil)) 14 9 (.node (.node .nil 15 10 .nil) 16 6 (.node .nil 17 7 .nil)))) 18 8 (.node (.node (.node .nil 19 11 (.node .nil 20 12 .nil)) 21 13 (.node (.node .nil 22 17 .nil) 23 18 (.node .nil 24 14 .nil))) 25 15 (.node (.node (.node .nil 26 16 .nil) 27 19 (.node .nil 28 20 .nil)) 29 26 (.node (.node .nil 30 21 .nil) 31 27 (.node .nil 32 22 .nil))))) (.node (.node (.node (.node .nil 0 0 (.node .nil 1 5 .nil)) 2 8 (.node (.node .nil 3 11 .nil) 4 12 (.node .nil 5 13 .nil))) 6 16 (.node (.node .nil 7 17 (.node .nil 8 18 .nil)) 9 14 (.node (.node .nil 10 15 .nil) 11 19 (.node .nil 12 20 .nil)))) 13 21 (.node (.node (.node .nil 14 24 (.node .nil 15 25 .nil)) 16 26 (.node (.node .nil 17 22 .nil) 18 23 (.node .nil 19 27 .nil))) 20 28 (.node (.node (.node .nil 21 30 .nil) 22 32 (.node .nil 23 4 .nil)) 24 7 (.node (.node .nil 25 9 .nil) 26 29 (.node .nil 27 31 .nil))))) 28)]

/-- The steps from `raw_19` to `source_19`. -/
def rawSteps_19 : List Step := [(.rename (.node (.node (.node (.node (.node .nil 0 0 .nil) 1 25 (.node .nil 2 1 .nil)) 3 2 (.node (.node .nil 4 26 .nil) 5 3 (.node .nil 6 4 (.node .nil 7 27 .nil)))) 8 5 (.node (.node (.node .nil 9 6 .nil) 10 7 (.node .nil 11 8 .nil)) 12 9 (.node (.node .nil 13 10 .nil) 14 11 (.node .nil 15 12 (.node .nil 16 14 .nil))))) 17 28 (.node (.node (.node (.node .nil 18 29 .nil) 19 15 (.node .nil 20 30 .nil)) 21 16 (.node (.node .nil 22 17 .nil) 23 31 (.node .nil 24 32 (.node .nil 25 18 .nil)))) 26 19 (.node (.node (.node .nil 27 13 .nil) 28 20 (.node .nil 29 21 .nil)) 30 22 (.node (.node .nil 31 33 .nil) 32 23 (.node .nil 33 34 (.node .nil 34 24 .nil)))))) (.node (.node (.node (.node (.node .nil 0 0 .nil) 1 2 (.node .nil 2 3 .nil)) 3 5 (.node (.node .nil 4 6 .nil) 5 8 (.node .nil 6 9 (.node .nil 7 10 .nil)))) 8 11 (.node (.node (.node .nil 9 12 .nil) 10 13 (.node .nil 11 14 .nil)) 12 15 (.node (.node .nil 13 27 .nil) 14 16 (.node .nil 15 19 (.node .nil 16 21 .nil))))) 17 22 (.node (.node (.node (.node .nil 18 25 .nil) 19 26 (.node .nil 20 28 .nil)) 21 29 (.node (.node .nil 22 30 .nil) 23 32 (.node .nil 24 34 (.node .nil 25 1 .nil)))) 26 4 (.node (.node (.node .nil 27 7 .nil) 28 17 (.node .nil 29 18 .nil)) 30 20 (.node (.node .nil 31 23 .nil) 32 24 (.node .nil 33 31 (.node .nil 34 33 .nil)))))) 35)]

/-- The steps from `raw_20` to `source_20`. -/
def rawSteps_20 : List Step := [(.copies [1, 2, 3, 18, 27]), (.drop [] [(19, .pair false), (28, .pair false)] (.node (.node (.node (.node (.node .nil 0 0 .nil) 4 3 (.node .nil 5 5 (.node .nil 6 3 .nil))) 7 3 (.node (.node .nil 8 3 (.node .nil 9 6 .nil)) 10 3 (.node .nil 11 3 (.node .nil 12 3 .nil)))) 13 8 (.node (.node (.node .nil 14 3 .nil) 15 3 (.node .nil 16 7 (.node .nil 17 3 .nil))) 19 9 (.node (.node .nil 20 10 (.node .nil 21 11 .nil)) 23 3 (.node .nil 24 1 (.node .nil 25 7 .nil))))) 26 3 (.node (.node (.node (.node .nil 28 9 .nil) 29 10 (.node .nil 30 1 (.node .nil 31 3 .nil))) 32 1 (.node (.node .nil 33 3 (.node .nil 34 3 .nil)) 35 3 (.node .nil 37 3 (.node .nil 38 7 .nil)))) 39 3 (.node (.node (.node .nil 40 7 .nil) 41 3 (.node .nil 42 8 (.node .nil 43 8 .nil))) 44 8 (.node (.node .nil 45 8 (.node .nil 46 3 .nil)) 47 1 (.node .nil 48 3 (.node .nil 49 8 .nil))))))), (.rename (.node (.node (.node (.node (.node .nil 0 0 .nil) 4 26 (.node .nil 5 1 (.node .nil 6 2 .nil))) 7 27 (.node (.node .nil 8 28 .nil) 9 3 (.node .nil 10 4 (.node .nil 11 29 .nil)))) 12 5 (.node (.node (.node .nil 13 6 .nil) 14 7 (.node .nil 15 30 (.node .nil 16 8 .nil))) 17 31 (.node (.node .nil 20 9 (.node .nil 21 10 .nil)) 23 32 (.node .nil 24 12 (.node .nil 25 13 .nil))))) 26 33 (.node (.node (.node (.node .nil 29 14 .nil) 30 15 (.node .nil 31 34 (.node .nil 32 16 .nil))) 33 17 (.node (.node .nil 34 35 .nil) 35 36 (.node .nil 37 37 (.node .nil 38 18 .nil)))) 39 38 (.node (.node (.node .nil 40 19 .nil) 41 20 (.node .nil 42 21 (.node .nil 43 22 .nil))) 44 11 (.node (.node .nil 45 23 (.node .nil 46 39 .nil)) 47 24 (.node .nil 48 40 (.node .nil 49 25 .nil)))))) (.node (.node (.node (.node (.node .nil 0 0 .nil) 1 5 (.node .nil 2 6 (.node .nil 3 9 .nil))) 4 10 (.node (.node .nil 5 12 .nil) 6 13 (.node .nil 7 14 (.node .nil 8 16 .nil)))) 9 20 (.node (.node (.node .nil 10 21 .nil) 11 44 (.node .nil 12 24 (.node .nil 13 25 .nil))) 14 29 (.node (.node .nil 15 30 (.node .nil 16 32 .nil)) 17 33 (.node .nil 18 38 (.node .nil 19 40 .nil))))) 20 41 (.node (.node (.node (.node .nil 21 42 .nil) 22 43 (.node .nil 23 45 (.node .nil 24 47 .nil))) 25 49 (.node (.node .nil 26 4 .nil) 27 7 (.node .nil 28 8 (.node .nil 29 11 .nil)))) 30 15 (.node (.node (.node .nil 31 17 .nil) 32 23 (.node .nil 33 26 (.node .nil 34 31 .nil))) 35 34 (.node (.node .nil 36 35 (.node .nil 37 37 .nil)) 38 39 (.node .nil 39 46 (.node .nil 40 48 .nil)))))) 41)]

/-- The steps from `raw_21` to `source_21`. -/
def rawSteps_21 : List Step := [(.rename (.node (.node (.node .nil 0 0 .nil) 1 4 (.node .nil 2 1 .nil)) 3 5 (.node (.node .nil 4 2 .nil) 5 6 (.node .nil 6 3 .nil))) (.node (.node (.node .nil 0 0 .nil) 1 2 (.node .nil 2 4 .nil)) 3 6 (.node (.node .nil 4 1 .nil) 5 3 (.node .nil 6 5 .nil))) 7)]

attribute [local cbv_eval] callee_0 callee_1 callee_2 callee_3 callee_4 callee_5

set_option maxHeartbeats 1036000 in
set_option cbv.maxSteps 1690000 in
set_option maxRecDepth 11950 in
/-- The steps from exported functions to the canonical ones, evaluated, and the names that each calls. -/
theorem raw_steps_0 :
    Walk.everyBody (callsTo false []) source_0.body.toList = true ∧
    Step.chain .ub rawSteps_0 raw_0 = Step.chain .eq [] source_0 ∧
    Walk.everyBody (callsTo false []) raw_0.body.toList = true ∧
    Walk.everyBody (callsTo false []) source_1.body.toList = true ∧
    Step.chain .eq rawSteps_1 raw_1 = Step.chain .eq [] source_1 ∧
    Walk.everyBody (callsTo false []) raw_1.body.toList = true ∧
    Walk.everyBody (callsTo false ["debug.FullPanic((function 'defaultPanic')).outOfBounds"]) source_2.body.toList = true ∧
    Step.chain .ub rawSteps_2 raw_2 = Step.chain .eq [] source_2 ∧
    Walk.everyBody (callsTo false ["debug.FullPanic((function 'defaultPanic')).outOfBounds"]) raw_2.body.toList = true ∧
    Walk.everyBody (callsTo false []) source_3.body.toList = true ∧
    Step.chain .eq rawSteps_3 raw_3 = Step.chain .eq [] source_3 ∧
    Walk.everyBody (callsTo false []) raw_3.body.toList = true ∧
    Walk.everyBody (callsTo false ["debug.FullPanic((function 'defaultPanic')).invalidEnumValue"]) source_4.body.toList = true ∧
    Step.chain .eq rawSteps_4 raw_4 = Step.chain .eq [] source_4 ∧
    Walk.everyBody (callsTo false ["debug.FullPanic((function 'defaultPanic')).invalidEnumValue"]) raw_4.body.toList = true ∧
    Walk.everyBody (callsTo false ["debug.FullPanic((function 'defaultPanic')).copyLenMismatch", "debug.FullPanic((function 'defaultPanic')).memcpyAlias"]) source_5.body.toList = true ∧
    Step.chain .eq rawSteps_5 raw_5 = Step.chain .eq [] source_5 ∧
    Walk.everyBody (callsTo false ["debug.FullPanic((function 'defaultPanic')).copyLenMismatch", "debug.FullPanic((function 'defaultPanic')).memcpyAlias"]) raw_5.body.toList = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cbv

set_option maxHeartbeats 988000 in
set_option cbv.maxSteps 1570000 in
set_option maxRecDepth 11350 in
/-- The steps from exported functions to the canonical ones, evaluated, and the names that each calls. -/
theorem raw_steps_1 :
    Walk.everyBody (callsTo false ["debug.FullPanic((function 'defaultPanic')).outOfBounds", "debug.FullPanic((function 'defaultPanic')).copyLenMismatch"]) source_6.body.toList = true ∧
    Step.chain .le rawSteps_6 raw_6 = Step.chain .eq [] source_6 ∧
    Walk.everyBody (callsTo false ["debug.FullPanic((function 'defaultPanic')).outOfBounds", "debug.FullPanic((function 'defaultPanic')).copyLenMismatch"]) raw_6.body.toList = true ∧
    Walk.everyBody (callsTo false ["debug.FullPanic((function 'defaultPanic')).outOfBounds"]) source_7.body.toList = true ∧
    Step.chain .eq rawSteps_7 raw_7 = Step.chain .eq [] source_7 ∧
    Walk.everyBody (callsTo false ["debug.FullPanic((function 'defaultPanic')).outOfBounds"]) raw_7.body.toList = true ∧
    Walk.everyBody (callsTo false []) source_8.body.toList = true ∧
    Step.chain .eq rawSteps_8 raw_8 = Step.chain .eq [] source_8 ∧
    Walk.everyBody (callsTo false []) raw_8.body.toList = true ∧
    Walk.everyBody (callsTo false []) source_9.body.toList = true ∧
    Step.chain .eq rawSteps_9 raw_9 = Step.chain .eq [] source_9 ∧
    Walk.everyBody (callsTo false []) raw_9.body.toList = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cbv

set_option maxHeartbeats 1172000 in
set_option cbv.maxSteps 2030000 in
set_option maxRecDepth 13650 in
/-- The steps from exported functions to the canonical ones, evaluated, and the names that each calls. -/
theorem raw_steps_2 :
    Walk.everyBody (callsTo false []) source_10.body.toList = true ∧
    Step.chain .ub rawSteps_10 raw_10 = Step.chain .eq [] source_10 ∧
    Walk.everyBody (callsTo false []) raw_10.body.toList = true ∧
    Walk.everyBody (callsTo false []) source_11.body.toList = true ∧
    Step.chain .le rawSteps_11 raw_11 = Step.chain .eq [] source_11 ∧
    Walk.everyBody (callsTo false []) raw_11.body.toList = true ∧
    Walk.everyBody (callsTo false ["debug.FullPanic((function 'defaultPanic')).outOfBounds"]) source_12.body.toList = true ∧
    Step.chain .ub rawSteps_12 raw_12 = Step.chain .eq [] source_12 ∧
    Walk.everyBody (callsTo false ["debug.FullPanic((function 'defaultPanic')).outOfBounds"]) raw_12.body.toList = true ∧
    Walk.everyBody (callsTo false []) source_13.body.toList = true ∧
    Step.chain .ub rawSteps_13 raw_13 = Step.chain .eq [] source_13 ∧
    Walk.everyBody (callsTo false []) raw_13.body.toList = true ∧
    Walk.everyBody (callsTo false []) source_15.body.toList = true ∧
    Step.chain .ub rawSteps_15 raw_15 = Step.chain .eq [] source_15 ∧
    Walk.everyBody (callsTo false []) raw_15.body.toList = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cbv

set_option maxHeartbeats 1060000 in
set_option cbv.maxSteps 1750000 in
set_option maxRecDepth 12250 in
/-- The steps from exported functions to the canonical ones, evaluated, and the names that each calls. -/
theorem raw_steps_3 :
    Walk.everyBody (callsTo false ["debug.FullPanic((function 'defaultPanic')).outOfBounds"]) source_16.body.toList = true ∧
    Step.chain .ub rawSteps_16 raw_16 = Step.chain .eq [] source_16 ∧
    Walk.everyBody (callsTo false ["debug.FullPanic((function 'defaultPanic')).outOfBounds"]) raw_16.body.toList = true ∧
    Walk.everyBody (callsTo false ["debug.FullPanic((function 'defaultPanic')).startGreaterThanEnd", "debug.FullPanic((function 'defaultPanic')).outOfBounds", "debug.FullPanic((function 'defaultPanic')).sentinelMismatch__anon_1459dd027f9d"]) source_17.body.toList = true ∧
    Step.chain .le rawSteps_17 raw_17 = Step.chain .eq [] source_17 ∧
    Walk.everyBody (callsTo false ["debug.FullPanic((function 'defaultPanic')).startGreaterThanEnd", "debug.FullPanic((function 'defaultPanic')).outOfBounds", "debug.FullPanic((function 'defaultPanic')).sentinelMismatch__anon_1459dd027f9d"]) raw_17.body.toList = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cbv

set_option maxHeartbeats 924000 in
set_option cbv.maxSteps 1410000 in
set_option maxRecDepth 10550 in
/-- The steps from exported functions to the canonical ones, evaluated, and the names that each calls. -/
theorem raw_steps_4 :
    Walk.everyBody (callsTo false ["debug.FullPanic((function 'defaultPanic')).startGreaterThanEnd", "debug.FullPanic((function 'defaultPanic')).outOfBounds", "slices.sumSlice"]) source_18.body.toList = true ∧
    Step.chain .le rawSteps_18 raw_18 = Step.chain .eq [] source_18 ∧
    Walk.everyBody (callsTo false ["debug.FullPanic((function 'defaultPanic')).startGreaterThanEnd", "debug.FullPanic((function 'defaultPanic')).outOfBounds", "slices.sumSlice"]) raw_18.body.toList = true ∧
    Walk.everyBody (callsTo false []) source_19.body.toList = true ∧
    Step.chain .eq rawSteps_19 raw_19 = Step.chain .eq [] source_19 ∧
    Walk.everyBody (callsTo false []) raw_19.body.toList = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cbv

set_option maxHeartbeats 812000 in
set_option cbv.maxSteps 1130000 in
set_option maxRecDepth 9150 in
/-- The steps from exported functions to the canonical ones, evaluated, and the names that each calls. -/
theorem raw_steps_5 :
    Walk.everyBody (callsTo false []) source_20.body.toList = true ∧
    Step.chain .ub rawSteps_20 raw_20 = Step.chain .eq [] source_20 ∧
    Walk.everyBody (callsTo false []) raw_20.body.toList = true ∧
    Walk.everyBody (callsTo false ["slices.sumSlice"]) source_21.body.toList = true ∧
    Step.chain .eq rawSteps_21 raw_21 = Step.chain .eq [] source_21 ∧
    Walk.everyBody (callsTo false ["slices.sumSlice"]) raw_21.body.toList = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cbv

theorem raw_bound_0 : Bound .ub raw_0 source_0 :=
  Step.bound_of_chain _ _ raw_steps_0.2.1 rfl

theorem raw_bound_1 : Bound .eq raw_1 source_1 :=
  Step.bound_of_chain _ _ raw_steps_0.2.2.2.2.1 rfl

theorem raw_bound_2 : Bound .ub raw_2 source_2 :=
  Step.bound_of_chain _ _ raw_steps_0.2.2.2.2.2.2.2.1 rfl

theorem raw_bound_3 : Bound .eq raw_3 source_3 :=
  Step.bound_of_chain _ _ raw_steps_0.2.2.2.2.2.2.2.2.2.2.1 rfl

theorem raw_bound_4 : Bound .eq raw_4 source_4 :=
  Step.bound_of_chain _ _ raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl

theorem raw_bound_5 : Bound .eq raw_5 source_5 :=
  Step.bound_of_chain _ _ raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl

theorem raw_bound_6 : Bound .le raw_6 source_6 :=
  Step.bound_of_chain _ _ raw_steps_1.2.1 rfl

theorem raw_bound_7 : Bound .eq raw_7 source_7 :=
  Step.bound_of_chain _ _ raw_steps_1.2.2.2.2.1 rfl

theorem raw_bound_8 : Bound .eq raw_8 source_8 :=
  Step.bound_of_chain _ _ raw_steps_1.2.2.2.2.2.2.2.1 rfl

theorem raw_bound_9 : Bound .eq raw_9 source_9 :=
  Step.bound_of_chain _ _ raw_steps_1.2.2.2.2.2.2.2.2.2.2.1 rfl

theorem raw_bound_10 : Bound .ub raw_10 source_10 :=
  Step.bound_of_chain _ _ raw_steps_2.2.1 rfl

theorem raw_bound_11 : Bound .le raw_11 source_11 :=
  Step.bound_of_chain _ _ raw_steps_2.2.2.2.2.1 rfl

theorem raw_bound_12 : Bound .ub raw_12 source_12 :=
  Step.bound_of_chain _ _ raw_steps_2.2.2.2.2.2.2.2.1 rfl

theorem raw_bound_13 : Bound .ub raw_13 source_13 :=
  Step.bound_of_chain _ _ raw_steps_2.2.2.2.2.2.2.2.2.2.2.1 rfl

theorem raw_bound_15 : Bound .ub raw_15 source_15 :=
  Step.bound_of_chain _ _ raw_steps_2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl

theorem raw_bound_16 : Bound .ub raw_16 source_16 :=
  Step.bound_of_chain _ _ raw_steps_3.2.1 rfl

theorem raw_bound_17 : Bound .le raw_17 source_17 :=
  Step.bound_of_chain _ _ raw_steps_3.2.2.2.2.1 rfl

theorem raw_bound_18 : Bound .le raw_18 source_18 :=
  Step.bound_of_chain _ _ raw_steps_4.2.1 rfl

theorem raw_bound_19 : Bound .eq raw_19 source_19 :=
  Step.bound_of_chain _ _ raw_steps_4.2.2.2.2.1 rfl

theorem raw_bound_20 : Bound .ub raw_20 source_20 :=
  Step.bound_of_chain _ _ raw_steps_5.2.1 rfl

theorem raw_bound_21 : Bound .eq raw_21 source_21 :=
  Step.bound_of_chain _ _ raw_steps_5.2.2.2.2.1 rfl

theorem rawRefs : _root_.Air2Lean.Eval.refs program.funcs = _root_.Air2Lean.Eval.refs rawProgram.funcs :=
  refs_of_shells rawShells

-- The exported program's step policy.
theorem rawPolicies_row_0 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_0
    ⟨0, true, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_1 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_1
    ⟨4, true, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_2 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_2
    ⟨11, true, false, false, false, [], [], [23]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_3 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_3
    ⟨8, true, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_4 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_4
    ⟨17, true, false, false, false, [], [], [25]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_5 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_5
    ⟨5, true, false, false, false, [], [], [24, 22]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_6 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_6
    ⟨19, true, false, false, false, [], [], [23, 23, 24]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_7 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_7
    ⟨18, false, false, false, false, [], [], [23]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_8 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_8
    ⟨14, true, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_9 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_9
    ⟨3, true, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_10 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_10
    ⟨21, true, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_11 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_11
    ⟨7, true, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_12 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_12
    ⟨16, true, false, false, false, [], [], [23]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_13 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_13
    ⟨15, true, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_14 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_14
    ⟨12, true, false, false, false, [], [], [23, 23, 23, 23]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_15 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_15
    ⟨10, true, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_16 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_16
    ⟨20, true, false, false, false, [], [], [23, 23]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_17 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_17
    ⟨1, true, false, false, false, [], [], [26, 23, 27]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_18 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_18
    ⟨9, true, false, false, false, [13], [], [26, 23, 13]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_19 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_19
    ⟨13, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_20 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_20
    ⟨2, true, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_21 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_21
    ⟨6, true, false, false, false, [13], [], [13]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

/-- The rows of the functions of `rawProgram`. -/
def rawPolicies_rows : List _root_.Air2Lean.Eval.Fn :=
  [⟨0, true, false, false, false, [], [], []⟩,
    ⟨4, true, false, false, false, [], [], []⟩,
    ⟨11, true, false, false, false, [], [], [23]⟩,
    ⟨8, true, false, false, false, [], [], []⟩,
    ⟨17, true, false, false, false, [], [], [25]⟩,
    ⟨5, true, false, false, false, [], [], [24, 22]⟩,
    ⟨19, true, false, false, false, [], [], [23, 23, 24]⟩,
    ⟨18, false, false, false, false, [], [], [23]⟩,
    ⟨14, true, false, false, false, [], [], []⟩,
    ⟨3, true, false, false, false, [], [], []⟩,
    ⟨21, true, false, false, false, [], [], []⟩,
    ⟨7, true, false, false, false, [], [], []⟩,
    ⟨16, true, false, false, false, [], [], [23]⟩,
    ⟨15, true, false, false, false, [], [], []⟩,
    ⟨12, true, false, false, false, [], [], [23, 23, 23, 23]⟩,
    ⟨10, true, false, false, false, [], [], []⟩,
    ⟨20, true, false, false, false, [], [], [23, 23]⟩,
    ⟨1, true, false, false, false, [], [], [26, 23, 27]⟩,
    ⟨9, true, false, false, false, [13], [], [26, 23, 13]⟩,
    ⟨13, false, false, false, false, [], [], []⟩,
    ⟨2, true, false, false, false, [], [], []⟩,
    ⟨6, true, false, false, false, [13], [], [13]⟩]

set_option maxHeartbeats 400000 in
theorem rawPolicies_table : _root_.Air2Lean.Eval.policies policies_codes.length rawPolicies_rows [] [] =
    [⟨true, false, false⟩,
      ⟨true, false, false⟩,
      ⟨true, false, false⟩,
      ⟨true, false, false⟩,
      ⟨true, false, false⟩,
      ⟨true, false, false⟩,
      ⟨true, false, false⟩,
      ⟨false, false, false⟩,
      ⟨true, false, false⟩,
      ⟨true, false, false⟩,
      ⟨true, false, false⟩,
      ⟨true, false, false⟩,
      ⟨true, false, false⟩,
      ⟨true, false, false⟩,
      ⟨true, false, false⟩,
      ⟨true, false, false⟩,
      ⟨true, false, false⟩,
      ⟨true, false, false⟩,
      ⟨true, false, false⟩,
      ⟨false, false, false⟩,
      ⟨true, false, false⟩,
      ⟨true, false, false⟩] :=
  _root_.Air2Lean.Eval.policies_of (by decide +kernel)

theorem rawPolicies_all : _root_.Air2Lean.Eval.Rows policies_codes (_root_.Air2Lean.Eval.refs program.funcs) rawProgram.funcs.toList rawPolicies_rows :=
  ⟨rawPolicies_row_0, rawPolicies_row_1, rawPolicies_row_2, rawPolicies_row_3, rawPolicies_row_4, rawPolicies_row_5, rawPolicies_row_6, rawPolicies_row_7, rawPolicies_row_8, rawPolicies_row_9, rawPolicies_row_10, rawPolicies_row_11, rawPolicies_row_12, rawPolicies_row_13, rawPolicies_row_14, rawPolicies_row_15, rawPolicies_row_16, rawPolicies_row_17, rawPolicies_row_18, rawPolicies_row_19, rawPolicies_row_20, rawPolicies_row_21, trivial⟩

set_option maxHeartbeats 400000 in
theorem rawPolicies : rawProgram.tickPolicies =
    #[("slices.at", { loop := true, entry := false, frame := false }),
      ("slices.bump", { loop := true, entry := false, frame := false }),
      ("slices.bumpAt", { loop := true, entry := false, frame := false }),
      ("slices.clear", { loop := true, entry := false, frame := false }),
      ("slices.colorName", { loop := true, entry := false, frame := false }),
      ("slices.copy", { loop := true, entry := false, frame := false }),
      ("slices.copyWithin", { loop := true, entry := false, frame := false }),
      ("slices.factorial", { loop := false, entry := false, frame := false }),
      ("slices.failName", { loop := true, entry := false, frame := false }),
      ("slices.fill", { loop := true, entry := false, frame := false }),
      ("slices.indexOfScalar", { loop := true, entry := false, frame := false }),
      ("slices.lenOr", { loop := true, entry := false, frame := false }),
      ("slices.localArr", { loop := true, entry := false, frame := false }),
      ("slices.prevItem", { loop := true, entry := false, frame := false }),
      ("slices.reverse", { loop := true, entry := false, frame := false }),
      ("slices.second", { loop := true, entry := false, frame := false }),
      ("slices.sentinelArr", { loop := true, entry := false, frame := false }),
      ("slices.subZ", { loop := true, entry := false, frame := false }),
      ("slices.sumMid", { loop := true, entry := false, frame := false }),
      ("slices.sumSlice", { loop := false, entry := false, frame := false }),
      ("slices.sumZ", { loop := true, entry := false, frame := false }),
      ("slices.total", { loop := true, entry := false, frame := false })] :=
  _root_.Air2Lean.Eval.tickPolicies_of policies_order rawRefs rawPolicies_all
    (by decide +kernel) (by decide +kernel) rfl rawPolicies_table

theorem rawFuncs_names : (rawProgram.funcs.toList.map (·.name)).Nodup := names_of_shells rawShells policies_names

theorem rawLookup_0 : rawProgram.lookup "slices.at" = some raw_0 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 0 rfl rfl
theorem rawTick_0 : rawProgram.tickPolicy "slices.at" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 0 rfl
theorem rawLookup_1 : rawProgram.lookup "slices.bump" = some raw_1 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 1 rfl rfl
theorem rawTick_1 : rawProgram.tickPolicy "slices.bump" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 1 rfl
theorem rawLookup_2 : rawProgram.lookup "slices.bumpAt" = some raw_2 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 2 rfl rfl
theorem rawTick_2 : rawProgram.tickPolicy "slices.bumpAt" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 2 rfl
theorem rawLookup_3 : rawProgram.lookup "slices.clear" = some raw_3 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 3 rfl rfl
theorem rawTick_3 : rawProgram.tickPolicy "slices.clear" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 3 rfl
theorem rawLookup_4 : rawProgram.lookup "slices.colorName" = some raw_4 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 4 rfl rfl
theorem rawTick_4 : rawProgram.tickPolicy "slices.colorName" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 4 rfl
theorem rawLookup_5 : rawProgram.lookup "slices.copy" = some raw_5 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 5 rfl rfl
theorem rawTick_5 : rawProgram.tickPolicy "slices.copy" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 5 rfl
theorem rawLookup_6 : rawProgram.lookup "slices.copyWithin" = some raw_6 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 6 rfl rfl
theorem rawTick_6 : rawProgram.tickPolicy "slices.copyWithin" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 6 rfl
theorem rawLookup_7 : rawProgram.lookup "slices.factorial" = some raw_7 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 7 rfl rfl
theorem rawTick_7 : rawProgram.tickPolicy "slices.factorial" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 7 rfl
theorem rawLookup_8 : rawProgram.lookup "slices.failName" = some raw_8 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 8 rfl rfl
theorem rawTick_8 : rawProgram.tickPolicy "slices.failName" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 8 rfl
theorem rawLookup_9 : rawProgram.lookup "slices.fill" = some raw_9 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 9 rfl rfl
theorem rawTick_9 : rawProgram.tickPolicy "slices.fill" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 9 rfl
theorem rawLookup_10 : rawProgram.lookup "slices.indexOfScalar" = some raw_10 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 10 rfl rfl
theorem rawTick_10 : rawProgram.tickPolicy "slices.indexOfScalar" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 10 rfl
theorem rawLookup_11 : rawProgram.lookup "slices.lenOr" = some raw_11 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 11 rfl rfl
theorem rawTick_11 : rawProgram.tickPolicy "slices.lenOr" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 11 rfl
theorem rawLookup_12 : rawProgram.lookup "slices.localArr" = some raw_12 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 12 rfl rfl
theorem rawTick_12 : rawProgram.tickPolicy "slices.localArr" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 12 rfl
theorem rawLookup_13 : rawProgram.lookup "slices.prevItem" = some raw_13 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 13 rfl rfl
theorem rawTick_13 : rawProgram.tickPolicy "slices.prevItem" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 13 rfl
theorem rawLookup_15 : rawProgram.lookup "slices.second" = some raw_15 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 15 rfl rfl
theorem rawTick_15 : rawProgram.tickPolicy "slices.second" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 15 rfl
theorem rawLookup_16 : rawProgram.lookup "slices.sentinelArr" = some raw_16 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 16 rfl rfl
theorem rawTick_16 : rawProgram.tickPolicy "slices.sentinelArr" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 16 rfl
theorem rawLookup_17 : rawProgram.lookup "slices.subZ" = some raw_17 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 17 rfl rfl
theorem rawTick_17 : rawProgram.tickPolicy "slices.subZ" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 17 rfl
theorem rawLookup_18 : rawProgram.lookup "slices.sumMid" = some raw_18 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 18 rfl rfl
theorem rawTick_18 : rawProgram.tickPolicy "slices.sumMid" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 18 rfl
theorem rawLookup_19 : rawProgram.lookup "slices.sumSlice" = some raw_19 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 19 rfl rfl
theorem rawTick_19 : rawProgram.tickPolicy "slices.sumSlice" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 19 rfl
theorem rawLookup_20 : rawProgram.lookup "slices.sumZ" = some raw_20 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 20 rfl rfl
theorem rawTick_20 : rawProgram.tickPolicy "slices.sumZ" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 20 rfl
theorem rawLookup_21 : rawProgram.lookup "slices.total" = some raw_21 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 21 rfl rfl
theorem rawTick_21 : rawProgram.tickPolicy "slices.total" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 21 rfl

def rawNames_eq : Table := ["slices.bump", "slices.clear", "slices.colorName", "slices.copy", "slices.factorial", "slices.failName", "slices.fill", "slices.sumSlice", "slices.total"]

def rawCalled_eq : Table := rawNames_eq

theorem raw_run_eq {n : String} (hn : n ∈ rawNames_eq) (args : List Value) :
    (run rawProgram n args) = (run program n args) :=
  have h : Linked .eq rawProgram program rawNames_eq := ⟨⟨raw_1, source_1, rawLookup_1, lookup_bump, raw_bound_1.mono (by decide)⟩, ⟨⟨raw_3, source_3, rawLookup_3, lookup_clear, raw_bound_3.mono (by decide)⟩, ⟨⟨raw_4, source_4, rawLookup_4, lookup_colorName, raw_bound_4.mono (by decide)⟩, ⟨⟨raw_5, source_5, rawLookup_5, lookup_copy, raw_bound_5.mono (by decide)⟩, ⟨⟨raw_7, source_7, rawLookup_7, lookup_factorial, raw_bound_7.mono (by decide)⟩, ⟨⟨raw_8, source_8, rawLookup_8, lookup_failName, raw_bound_8.mono (by decide)⟩, ⟨⟨raw_9, source_9, rawLookup_9, lookup_fill, raw_bound_9.mono (by decide)⟩, ⟨⟨raw_19, source_19, rawLookup_19, lookup_sumSlice, raw_bound_19.mono (by decide)⟩, ⟨⟨raw_21, source_21, rawLookup_21, lookup_total, raw_bound_21.mono (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩
  run_linked (r := .eq) (called := rawCalled_eq) h rawAlike (samePolicy_of ⟨rawTick_1.trans tick_bump.symm, ⟨rawTick_3.trans tick_clear.symm, ⟨rawTick_4.trans tick_colorName.symm, ⟨rawTick_5.trans tick_copy.symm, ⟨rawTick_7.trans tick_factorial.symm, ⟨rawTick_8.trans tick_failName.symm, ⟨rawTick_9.trans tick_fill.symm, ⟨rawTick_19.trans tick_sumSlice.symm, ⟨rawTick_21.trans tick_total.symm, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩)
    (closed_of_calls ⟨⟨raw_1, false, _, rawLookup_1, raw_steps_0.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_3, false, _, rawLookup_3, raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_4, false, _, rawLookup_4, raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_5, false, _, rawLookup_5, raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, .inl rfl, by decide +kernel⟩, ⟨⟨raw_7, false, _, rawLookup_7, raw_steps_1.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_8, false, _, rawLookup_8, raw_steps_1.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_9, false, _, rawLookup_9, raw_steps_1.2.2.2.2.2.2.2.2.2.2.2, .inl rfl, by decide +kernel⟩, ⟨⟨raw_19, false, _, rawLookup_19, raw_steps_4.2.2.2.2.2, .inl rfl, by decide +kernel⟩, ⟨⟨raw_21, false, _, rawLookup_21, raw_steps_5.2.2.2.2.2, .inl rfl, by decide +kernel⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩)
    (closed_of_calls ⟨⟨source_1, false, _, lookup_bump, raw_steps_0.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_3, false, _, lookup_clear, raw_steps_0.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_4, false, _, lookup_colorName, raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_5, false, _, lookup_copy, raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_7, false, _, lookup_factorial, raw_steps_1.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_8, false, _, lookup_failName, raw_steps_1.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_9, false, _, lookup_fill, raw_steps_1.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_19, false, _, lookup_sumSlice, raw_steps_4.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_21, false, _, lookup_total, raw_steps_5.2.2.2.1, .inl rfl, by decide +kernel⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩)
    (fun _ h => .inl h) hn args

def rawNames_le : Table := ["slices.bump", "slices.clear", "slices.colorName", "slices.copy", "slices.copyWithin", "slices.factorial", "slices.failName", "slices.fill", "slices.lenOr", "slices.subZ", "slices.sumMid", "slices.sumSlice", "slices.total"]

def rawCalled_le : Table := rawNames_le

theorem raw_run_le {n : String} (hn : n ∈ rawNames_le) (args : List Value) :
    RlM .le (run rawProgram n args) (run program n args) :=
  have h : Linked .le rawProgram program rawNames_le := ⟨⟨raw_1, source_1, rawLookup_1, lookup_bump, raw_bound_1.mono (by decide)⟩, ⟨⟨raw_3, source_3, rawLookup_3, lookup_clear, raw_bound_3.mono (by decide)⟩, ⟨⟨raw_4, source_4, rawLookup_4, lookup_colorName, raw_bound_4.mono (by decide)⟩, ⟨⟨raw_5, source_5, rawLookup_5, lookup_copy, raw_bound_5.mono (by decide)⟩, ⟨⟨raw_6, source_6, rawLookup_6, lookup_copyWithin, raw_bound_6.mono (by decide)⟩, ⟨⟨raw_7, source_7, rawLookup_7, lookup_factorial, raw_bound_7.mono (by decide)⟩, ⟨⟨raw_8, source_8, rawLookup_8, lookup_failName, raw_bound_8.mono (by decide)⟩, ⟨⟨raw_9, source_9, rawLookup_9, lookup_fill, raw_bound_9.mono (by decide)⟩, ⟨⟨raw_11, source_11, rawLookup_11, lookup_lenOr, raw_bound_11.mono (by decide)⟩, ⟨⟨raw_17, source_17, rawLookup_17, lookup_subZ, raw_bound_17.mono (by decide)⟩, ⟨⟨raw_18, source_18, rawLookup_18, lookup_sumMid, raw_bound_18.mono (by decide)⟩, ⟨⟨raw_19, source_19, rawLookup_19, lookup_sumSlice, raw_bound_19.mono (by decide)⟩, ⟨⟨raw_21, source_21, rawLookup_21, lookup_total, raw_bound_21.mono (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  run_linked (r := .le) (called := rawCalled_le) h rawAlike (samePolicy_of ⟨rawTick_1.trans tick_bump.symm, ⟨rawTick_3.trans tick_clear.symm, ⟨rawTick_4.trans tick_colorName.symm, ⟨rawTick_5.trans tick_copy.symm, ⟨rawTick_6.trans tick_copyWithin.symm, ⟨rawTick_7.trans tick_factorial.symm, ⟨rawTick_8.trans tick_failName.symm, ⟨rawTick_9.trans tick_fill.symm, ⟨rawTick_11.trans tick_lenOr.symm, ⟨rawTick_17.trans tick_subZ.symm, ⟨rawTick_18.trans tick_sumMid.symm, ⟨rawTick_19.trans tick_sumSlice.symm, ⟨rawTick_21.trans tick_total.symm, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
    (closed_of_calls ⟨⟨raw_1, false, _, rawLookup_1, raw_steps_0.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_3, false, _, rawLookup_3, raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_4, false, _, rawLookup_4, raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_5, false, _, rawLookup_5, raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, .inl rfl, by decide +kernel⟩, ⟨⟨raw_6, false, _, rawLookup_6, raw_steps_1.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_7, false, _, rawLookup_7, raw_steps_1.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_8, false, _, rawLookup_8, raw_steps_1.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_9, false, _, rawLookup_9, raw_steps_1.2.2.2.2.2.2.2.2.2.2.2, .inl rfl, by decide +kernel⟩, ⟨⟨raw_11, false, _, rawLookup_11, raw_steps_2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_17, false, _, rawLookup_17, raw_steps_3.2.2.2.2.2, .inl rfl, by decide +kernel⟩, ⟨⟨raw_18, false, _, rawLookup_18, raw_steps_4.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_19, false, _, rawLookup_19, raw_steps_4.2.2.2.2.2, .inl rfl, by decide +kernel⟩, ⟨⟨raw_21, false, _, rawLookup_21, raw_steps_5.2.2.2.2.2, .inl rfl, by decide +kernel⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
    (closed_of_calls ⟨⟨source_1, false, _, lookup_bump, raw_steps_0.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_3, false, _, lookup_clear, raw_steps_0.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_4, false, _, lookup_colorName, raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_5, false, _, lookup_copy, raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_6, false, _, lookup_copyWithin, raw_steps_1.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_7, false, _, lookup_factorial, raw_steps_1.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_8, false, _, lookup_failName, raw_steps_1.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_9, false, _, lookup_fill, raw_steps_1.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_11, false, _, lookup_lenOr, raw_steps_2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_17, false, _, lookup_subZ, raw_steps_3.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_18, false, _, lookup_sumMid, raw_steps_4.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_19, false, _, lookup_sumSlice, raw_steps_4.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_21, false, _, lookup_total, raw_steps_5.2.2.2.1, .inl rfl, by decide +kernel⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
    (fun _ h => .inl h) hn args

def rawNames_ub : Table := ["slices.at", "slices.bump", "slices.bumpAt", "slices.clear", "slices.colorName", "slices.copy", "slices.copyWithin", "slices.factorial", "slices.failName", "slices.fill", "slices.indexOfScalar", "slices.lenOr", "slices.localArr", "slices.prevItem", "slices.second", "slices.sentinelArr", "slices.subZ", "slices.sumMid", "slices.sumSlice", "slices.sumZ", "slices.total"]

def rawCalled_ub : Table := rawNames_ub

theorem raw_run_ub {n : String} (hn : n ∈ rawNames_ub) (args : List Value) :
    RlM .ub (run rawProgram n args) (run program n args) :=
  have h : Linked .ub rawProgram program rawNames_ub := ⟨⟨raw_0, source_0, rawLookup_0, lookup_at, raw_bound_0.mono (by decide)⟩, ⟨⟨raw_1, source_1, rawLookup_1, lookup_bump, raw_bound_1.mono (by decide)⟩, ⟨⟨raw_2, source_2, rawLookup_2, lookup_bumpAt, raw_bound_2.mono (by decide)⟩, ⟨⟨raw_3, source_3, rawLookup_3, lookup_clear, raw_bound_3.mono (by decide)⟩, ⟨⟨raw_4, source_4, rawLookup_4, lookup_colorName, raw_bound_4.mono (by decide)⟩, ⟨⟨raw_5, source_5, rawLookup_5, lookup_copy, raw_bound_5.mono (by decide)⟩, ⟨⟨raw_6, source_6, rawLookup_6, lookup_copyWithin, raw_bound_6.mono (by decide)⟩, ⟨⟨raw_7, source_7, rawLookup_7, lookup_factorial, raw_bound_7.mono (by decide)⟩, ⟨⟨raw_8, source_8, rawLookup_8, lookup_failName, raw_bound_8.mono (by decide)⟩, ⟨⟨raw_9, source_9, rawLookup_9, lookup_fill, raw_bound_9.mono (by decide)⟩, ⟨⟨raw_10, source_10, rawLookup_10, lookup_indexOfScalar, raw_bound_10.mono (by decide)⟩, ⟨⟨raw_11, source_11, rawLookup_11, lookup_lenOr, raw_bound_11.mono (by decide)⟩, ⟨⟨raw_12, source_12, rawLookup_12, lookup_localArr, raw_bound_12.mono (by decide)⟩, ⟨⟨raw_13, source_13, rawLookup_13, lookup_prevItem, raw_bound_13.mono (by decide)⟩, ⟨⟨raw_15, source_15, rawLookup_15, lookup_second, raw_bound_15.mono (by decide)⟩, ⟨⟨raw_16, source_16, rawLookup_16, lookup_sentinelArr, raw_bound_16.mono (by decide)⟩, ⟨⟨raw_17, source_17, rawLookup_17, lookup_subZ, raw_bound_17.mono (by decide)⟩, ⟨⟨raw_18, source_18, rawLookup_18, lookup_sumMid, raw_bound_18.mono (by decide)⟩, ⟨⟨raw_19, source_19, rawLookup_19, lookup_sumSlice, raw_bound_19.mono (by decide)⟩, ⟨⟨raw_20, source_20, rawLookup_20, lookup_sumZ, raw_bound_20.mono (by decide)⟩, ⟨⟨raw_21, source_21, rawLookup_21, lookup_total, raw_bound_21.mono (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  run_linked (r := .ub) (called := rawCalled_ub) h rawAlike (samePolicy_of ⟨rawTick_0.trans tick_at.symm, ⟨rawTick_1.trans tick_bump.symm, ⟨rawTick_2.trans tick_bumpAt.symm, ⟨rawTick_3.trans tick_clear.symm, ⟨rawTick_4.trans tick_colorName.symm, ⟨rawTick_5.trans tick_copy.symm, ⟨rawTick_6.trans tick_copyWithin.symm, ⟨rawTick_7.trans tick_factorial.symm, ⟨rawTick_8.trans tick_failName.symm, ⟨rawTick_9.trans tick_fill.symm, ⟨rawTick_10.trans tick_indexOfScalar.symm, ⟨rawTick_11.trans tick_lenOr.symm, ⟨rawTick_12.trans tick_localArr.symm, ⟨rawTick_13.trans tick_prevItem.symm, ⟨rawTick_15.trans tick_second.symm, ⟨rawTick_16.trans tick_sentinelArr.symm, ⟨rawTick_17.trans tick_subZ.symm, ⟨rawTick_18.trans tick_sumMid.symm, ⟨rawTick_19.trans tick_sumSlice.symm, ⟨rawTick_20.trans tick_sumZ.symm, ⟨rawTick_21.trans tick_total.symm, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
    (closed_of_calls ⟨⟨raw_0, false, _, rawLookup_0, raw_steps_0.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_1, false, _, rawLookup_1, raw_steps_0.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_2, false, _, rawLookup_2, raw_steps_0.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_3, false, _, rawLookup_3, raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_4, false, _, rawLookup_4, raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_5, false, _, rawLookup_5, raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, .inl rfl, by decide +kernel⟩, ⟨⟨raw_6, false, _, rawLookup_6, raw_steps_1.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_7, false, _, rawLookup_7, raw_steps_1.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_8, false, _, rawLookup_8, raw_steps_1.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_9, false, _, rawLookup_9, raw_steps_1.2.2.2.2.2.2.2.2.2.2.2, .inl rfl, by decide +kernel⟩, ⟨⟨raw_10, false, _, rawLookup_10, raw_steps_2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_11, false, _, rawLookup_11, raw_steps_2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_12, false, _, rawLookup_12, raw_steps_2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_13, false, _, rawLookup_13, raw_steps_2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_15, false, _, rawLookup_15, raw_steps_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, .inl rfl, by decide +kernel⟩, ⟨⟨raw_16, false, _, rawLookup_16, raw_steps_3.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_17, false, _, rawLookup_17, raw_steps_3.2.2.2.2.2, .inl rfl, by decide +kernel⟩, ⟨⟨raw_18, false, _, rawLookup_18, raw_steps_4.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_19, false, _, rawLookup_19, raw_steps_4.2.2.2.2.2, .inl rfl, by decide +kernel⟩, ⟨⟨raw_20, false, _, rawLookup_20, raw_steps_5.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_21, false, _, rawLookup_21, raw_steps_5.2.2.2.2.2, .inl rfl, by decide +kernel⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
    (closed_of_calls ⟨⟨source_0, false, _, lookup_at, raw_steps_0.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_1, false, _, lookup_bump, raw_steps_0.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_2, false, _, lookup_bumpAt, raw_steps_0.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_3, false, _, lookup_clear, raw_steps_0.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_4, false, _, lookup_colorName, raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_5, false, _, lookup_copy, raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_6, false, _, lookup_copyWithin, raw_steps_1.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_7, false, _, lookup_factorial, raw_steps_1.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_8, false, _, lookup_failName, raw_steps_1.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_9, false, _, lookup_fill, raw_steps_1.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_10, false, _, lookup_indexOfScalar, raw_steps_2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_11, false, _, lookup_lenOr, raw_steps_2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_12, false, _, lookup_localArr, raw_steps_2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_13, false, _, lookup_prevItem, raw_steps_2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_15, false, _, lookup_second, raw_steps_2.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_16, false, _, lookup_sentinelArr, raw_steps_3.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_17, false, _, lookup_subZ, raw_steps_3.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_18, false, _, lookup_sumMid, raw_steps_4.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_19, false, _, lookup_sumSlice, raw_steps_4.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_20, false, _, lookup_sumZ, raw_steps_5.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_21, false, _, lookup_total, raw_steps_5.2.2.2.1, .inl rfl, by decide +kernel⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
    (fun _ h => .inl h) hn args

theorem rawClosedTable : Closed program table (table ++ []) = true :=
  closed_of_calls ⟨⟨source_0, false, _, lookup_at, raw_steps_0.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_1, false, _, lookup_bump, raw_steps_0.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_2, false, _, lookup_bumpAt, raw_steps_0.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_3, false, _, lookup_clear, raw_steps_0.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_4, false, _, lookup_colorName, raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_5, false, _, lookup_copy, raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_6, false, _, lookup_copyWithin, raw_steps_1.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_7, false, _, lookup_factorial, raw_steps_1.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_8, false, _, lookup_failName, raw_steps_1.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_9, false, _, lookup_fill, raw_steps_1.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_10, false, _, lookup_indexOfScalar, raw_steps_2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_11, false, _, lookup_lenOr, raw_steps_2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_12, false, _, lookup_localArr, raw_steps_2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_13, false, _, lookup_prevItem, raw_steps_2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_15, false, _, lookup_second, raw_steps_2.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_16, false, _, lookup_sentinelArr, raw_steps_3.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_17, false, _, lookup_subZ, raw_steps_3.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_20, false, _, lookup_sumZ, raw_steps_5.1, .inl rfl, by decide +kernel⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- `slices.at`, as exported. -/
theorem at_raw (p0 : Zig.Ptr) (p1 : BitVec 64) (m : Zig.Mem) :
    ((run rawProgram "slices.at" [(Value.ptr p0), (Value.int false 64 p1)]).run m).run = some (.error .illegal) ∨
      Lean.Order.PartialOrder.rel ((run rawProgram "slices.at" [(Value.ptr p0), (Value.int false 64 p1)]).run m)
      ((fun r => ((Value.int false 32 r.1), r.2)) <$> (Slices.«at» p0 p1).run m) := by
  have h : (run program "slices.at" [(Value.ptr p0), (Value.int false 64 p1)]).run m =
      (fun r => ((Value.int false 32 r.1), r.2)) <$> (Slices.«at» p0 p1).run m := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact at_run p0 p1 m
  exact (RlM.ub_at (raw_run_ub (n := "slices.at") (by decide) [(Value.ptr p0), (Value.int false 64 p1)]) m).imp id fun hr => h ▸ hr

/-- `slices.bump`, as exported. -/
theorem bump_raw  (m : Zig.Mem) :
    (run rawProgram "slices.bump" []).run m =
      (fun r => ((Value.int false 32 r.1), r.2)) <$> (Slices.bump ).run m := by
  have h : (run program "slices.bump" []).run m =
      (fun r => ((Value.int false 32 r.1), r.2)) <$> (Slices.bump ).run m := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact bump_run  m
  rw [raw_run_eq (n := "slices.bump") (by decide) []]
  exact h

/-- `slices.bumpAt`, as exported. -/
theorem bumpAt_raw (p0 : Zig.Ptr) (p1 : BitVec 64) (m : Zig.Mem) :
    ((run rawProgram "slices.bumpAt" [(Value.ptr p0), (Value.int false 64 p1)]).run m).run = some (.error .illegal) ∨
      Lean.Order.PartialOrder.rel ((run rawProgram "slices.bumpAt" [(Value.ptr p0), (Value.int false 64 p1)]).run m)
      ((fun r => ((Value.int false 8 r.1), r.2)) <$> (Slices.bumpAt p0 p1).run m) := by
  have h : (run program "slices.bumpAt" [(Value.ptr p0), (Value.int false 64 p1)]).run m =
      (fun r => ((Value.int false 8 r.1), r.2)) <$> (Slices.bumpAt p0 p1).run m := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact bumpAt_run p0 p1 m
  exact (RlM.ub_at (raw_run_ub (n := "slices.bumpAt") (by decide) [(Value.ptr p0), (Value.int false 64 p1)]) m).imp id fun hr => h ▸ hr

/-- `slices.clear`, as exported. -/
theorem clear_raw (p0 : Zig.Slice) (m : Zig.Mem) :
    (run rawProgram "slices.clear" [(Value.slice p0)]).run m =
      (fun r => (Value.void, r.2)) <$> (Slices.clear p0).run m := by
  have h : (run program "slices.clear" [(Value.slice p0)]).run m =
      (fun r => (Value.void, r.2)) <$> (Slices.clear p0).run m := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact clear_run p0 m
  rw [raw_run_eq (n := "slices.clear") (by decide) [(Value.slice p0)]]
  exact h

/-- `slices.colorName`, as exported. -/
theorem colorName_raw (p0 : enum_slices'Color) (m : Zig.Mem) :
    (run rawProgram "slices.colorName" [(Value.int false 2 (enum_slices'Color.bits p0))]).run m =
      (fun r => ((Value.slice r.1), r.2)) <$> (Slices.colorName p0).run m := by
  have h : (run program "slices.colorName" [(Value.int false 2 (enum_slices'Color.bits p0))]).run m =
      (fun r => ((Value.slice r.1), r.2)) <$> (Slices.colorName p0).run m := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact colorName_run p0 m
  rw [raw_run_eq (n := "slices.colorName") (by decide) [(Value.int false 2 (enum_slices'Color.bits p0))]]
  exact h

/-- `slices.copy`, as exported. -/
theorem copy_raw (p0 : Zig.Slice) (p1 : Zig.Slice) (m : Zig.Mem) :
    (run rawProgram "slices.copy" [(Value.slice p0), (Value.slice p1)]).run m =
      (fun r => (Value.void, r.2)) <$> (Slices.copy p0 p1).run m := by
  have h : (run program "slices.copy" [(Value.slice p0), (Value.slice p1)]).run m =
      (fun r => (Value.void, r.2)) <$> (Slices.copy p0 p1).run m := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact copy_run p0 p1 m
  rw [raw_run_eq (n := "slices.copy") (by decide) [(Value.slice p0), (Value.slice p1)]]
  exact h

/-- `slices.copyWithin`, as exported. -/
theorem copyWithin_raw (p0 : Zig.Slice) (p1 : BitVec 64) (p2 : BitVec 64) (p3 : BitVec 64) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((run rawProgram "slices.copyWithin" [(Value.slice p0), (Value.int false 64 p1), (Value.int false 64 p2), (Value.int false 64 p3)]).run m)
      ((fun r => (Value.void, r.2)) <$> (Slices.copyWithin p0 p1 p2 p3).run m) := by
  have h : (run program "slices.copyWithin" [(Value.slice p0), (Value.int false 64 p1), (Value.int false 64 p2), (Value.int false 64 p3)]).run m =
      (fun r => (Value.void, r.2)) <$> (Slices.copyWithin p0 p1 p2 p3).run m := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact copyWithin_run p0 p1 p2 p3 m
  have hr := RlM.le_at (raw_run_le (n := "slices.copyWithin") (by decide) [(Value.slice p0), (Value.int false 64 p1), (Value.int false 64 p2), (Value.int false 64 p3)]) m
  exact h ▸ hr

/-- `slices.factorial`, as exported. -/
theorem factorial_raw (p0 : BitVec 64) (m : Zig.Mem) :
    (run rawProgram "slices.factorial" [(Value.int false 64 p0)]).run m =
      (fun v => ((Value.int false 16 v), m)) <$> Slices.factorial p0 := by
  have h : (run program "slices.factorial" [(Value.int false 64 p0)]).run m =
      (fun v => ((Value.int false 16 v), m)) <$> Slices.factorial p0 := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact factorial_run p0 m
  rw [raw_run_eq (n := "slices.factorial") (by decide) [(Value.int false 64 p0)]]
  exact h

/-- `slices.failName`, as exported. -/
theorem failName_raw (p0 : BitVec 8) (m : Zig.Mem) :
    (run rawProgram "slices.failName" [(Value.int false 8 p0)]).run m =
      (fun r => ((Value.slice r.1), r.2)) <$> (Slices.failName p0).run m := by
  have h : (run program "slices.failName" [(Value.int false 8 p0)]).run m =
      (fun r => ((Value.slice r.1), r.2)) <$> (Slices.failName p0).run m := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact failName_run p0 m
  rw [raw_run_eq (n := "slices.failName") (by decide) [(Value.int false 8 p0)]]
  exact h

/-- `slices.fill`, as exported. -/
theorem fill_raw (p0 : Zig.Slice) (p1 : BitVec 8) (m : Zig.Mem) :
    (run rawProgram "slices.fill" [(Value.slice p0), (Value.int false 8 p1)]).run m =
      (fun r => (Value.void, r.2)) <$> (Slices.fill p0 p1).run m := by
  have h : (run program "slices.fill" [(Value.slice p0), (Value.int false 8 p1)]).run m =
      (fun r => (Value.void, r.2)) <$> (Slices.fill p0 p1).run m := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact fill_run p0 p1 m
  rw [raw_run_eq (n := "slices.fill") (by decide) [(Value.slice p0), (Value.int false 8 p1)]]
  exact h

/-- `slices.indexOfScalar`, as exported. -/
theorem indexOfScalar_raw (p0 : BitVec 8) (m : Zig.Mem) :
    ((run rawProgram "slices.indexOfScalar" [(Value.int false 8 p0)]).run m).run = some (.error .illegal) ∨
      Lean.Order.PartialOrder.rel ((run rawProgram "slices.indexOfScalar" [(Value.int false 8 p0)]).run m)
      ((fun r => ((Value.ofOpt (fun x => (Value.int false 64 x)) r.1), r.2)) <$> (Slices.indexOfScalar p0).run m) := by
  have h : (run program "slices.indexOfScalar" [(Value.int false 8 p0)]).run m =
      (fun r => ((Value.ofOpt (fun x => (Value.int false 64 x)) r.1), r.2)) <$> (Slices.indexOfScalar p0).run m := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact indexOfScalar_run p0 m
  exact (RlM.ub_at (raw_run_ub (n := "slices.indexOfScalar") (by decide) [(Value.int false 8 p0)]) m).imp id fun hr => h ▸ hr

/-- `slices.lenOr`, as exported. -/
theorem lenOr_raw (p0 : Option (Zig.Slice)) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((run rawProgram "slices.lenOr" [(Value.ofOpt (fun x => (Value.slice x)) p0)]).run m)
      ((fun r => ((Value.int false 64 r.1), r.2)) <$> (Slices.lenOr p0).run m) := by
  have h : (run program "slices.lenOr" [(Value.ofOpt (fun x => (Value.slice x)) p0)]).run m =
      (fun r => ((Value.int false 64 r.1), r.2)) <$> (Slices.lenOr p0).run m := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact lenOr_run p0 m
  have hr := RlM.le_at (raw_run_le (n := "slices.lenOr") (by decide) [(Value.ofOpt (fun x => (Value.slice x)) p0)]) m
  exact h ▸ hr

/-- `slices.localArr`, as exported. -/
theorem localArr_raw (p0 : BitVec 64) (m : Zig.Mem) :
    ((run rawProgram "slices.localArr" [(Value.int false 64 p0)]).run m).run = some (.error .illegal) ∨
      Lean.Order.PartialOrder.rel ((run rawProgram "slices.localArr" [(Value.int false 64 p0)]).run m)
      ((fun r => ((Value.int false 8 r.1), r.2)) <$> (Slices.localArr p0).run m) := by
  have h : (run program "slices.localArr" [(Value.int false 64 p0)]).run m =
      (fun r => ((Value.int false 8 r.1), r.2)) <$> (Slices.localArr p0).run m := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact localArr_run p0 m
  exact (RlM.ub_at (raw_run_ub (n := "slices.localArr") (by decide) [(Value.int false 64 p0)]) m).imp id fun hr => h ▸ hr

/-- `slices.prevItem`, as exported. -/
theorem prevItem_raw (p0 : Zig.Ptr) (m : Zig.Mem) :
    ((run rawProgram "slices.prevItem" [(Value.ptr p0)]).run m).run = some (.error .illegal) ∨
      Lean.Order.PartialOrder.rel ((run rawProgram "slices.prevItem" [(Value.ptr p0)]).run m)
      ((fun r => ((Value.int false 32 r.1), r.2)) <$> (Slices.prevItem p0).run m) := by
  have h : (run program "slices.prevItem" [(Value.ptr p0)]).run m =
      (fun r => ((Value.int false 32 r.1), r.2)) <$> (Slices.prevItem p0).run m := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact prevItem_run p0 m
  exact (RlM.ub_at (raw_run_ub (n := "slices.prevItem") (by decide) [(Value.ptr p0)]) m).imp id fun hr => h ▸ hr

/-- `slices.second`, as exported. -/
theorem second_raw (p0 : Zig.Ptr) (m : Zig.Mem) :
    ((run rawProgram "slices.second" [(Value.ptr p0)]).run m).run = some (.error .illegal) ∨
      Lean.Order.PartialOrder.rel ((run rawProgram "slices.second" [(Value.ptr p0)]).run m)
      ((fun r => ((Value.int false 32 r.1), r.2)) <$> (Slices.second p0).run m) := by
  have h : (run program "slices.second" [(Value.ptr p0)]).run m =
      (fun r => ((Value.int false 32 r.1), r.2)) <$> (Slices.second p0).run m := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact second_run p0 m
  exact (RlM.ub_at (raw_run_ub (n := "slices.second") (by decide) [(Value.ptr p0)]) m).imp id fun hr => h ▸ hr

/-- `slices.sentinelArr`, as exported. -/
theorem sentinelArr_raw (p0 : BitVec 64) (m : Zig.Mem) :
    ((run rawProgram "slices.sentinelArr" [(Value.int false 64 p0)]).run m).run = some (.error .illegal) ∨
      Lean.Order.PartialOrder.rel ((run rawProgram "slices.sentinelArr" [(Value.int false 64 p0)]).run m)
      ((fun r => ((Value.int false 8 r.1), r.2)) <$> (Slices.sentinelArr p0).run m) := by
  have h : (run program "slices.sentinelArr" [(Value.int false 64 p0)]).run m =
      (fun r => ((Value.int false 8 r.1), r.2)) <$> (Slices.sentinelArr p0).run m := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact sentinelArr_run p0 m
  exact (RlM.ub_at (raw_run_ub (n := "slices.sentinelArr") (by decide) [(Value.int false 64 p0)]) m).imp id fun hr => h ▸ hr

/-- `slices.subZ`, as exported. -/
theorem subZ_raw (p0 : Zig.Slice) (p1 : BitVec 64) (p2 : BitVec 64) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((run rawProgram "slices.subZ" [(Value.slice p0), (Value.int false 64 p1), (Value.int false 64 p2)]).run m)
      ((fun r => ((Value.slice r.1), r.2)) <$> (Slices.subZ p0 p1 p2).run m) := by
  have h : (run program "slices.subZ" [(Value.slice p0), (Value.int false 64 p1), (Value.int false 64 p2)]).run m =
      (fun r => ((Value.slice r.1), r.2)) <$> (Slices.subZ p0 p1 p2).run m := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact subZ_run p0 p1 p2 m
  have hr := RlM.le_at (raw_run_le (n := "slices.subZ") (by decide) [(Value.slice p0), (Value.int false 64 p1), (Value.int false 64 p2)]) m
  exact h ▸ hr

/-- `slices.sumMid`, as exported. -/
theorem sumMid_raw (p0 : Zig.Slice) (m : Zig.Mem) (hwf : m.ReadsWf) :
    RelN ReadErr true false ((run rawProgram "slices.sumMid" [(Value.slice p0)]).run m)
      ((fun r => ((Value.int false 32 r.1), r.2)) <$> (Slices.sumMid p0).run m) := by
  have h : RelN ReadErr false false ((run program "slices.sumMid" [(Value.slice p0)]).run m)
      ((fun r => ((Value.int false 32 r.1), r.2)) <$> (Slices.sumMid p0).run m) := by
    exact sumMid_run p0 m hwf
  have hr := RlM.le_at (raw_run_le (n := "slices.sumMid") (by decide) [(Value.slice p0)]) m
  exact RelN.of_le hr h

/-- `slices.sumSlice`, as exported. -/
theorem sumSlice_raw (p0 : Zig.Slice) (m : Zig.Mem) (hwf : m.ClockWf)
    (a0 : Array (BitVec 32)) (m0 : Zig.Mem)
    (r0 : ((Zig.readSlice (BitVec 32) 4 p0).run m).run = some (.ok (a0, m0))) :
    RelR (fun p q => p.1 = q.1 ∧ UpToReads m p.2 ∧ q.2 = m)
      ((run rawProgram "slices.sumSlice" [Value.slice p0]).run m)
      ((fun v => ((Value.int false 32 v), m)) <$> Slices.sumSlice a0) := by
  have h : RelR (fun p q => p.1 = q.1 ∧ UpToReads m p.2 ∧ q.2 = m)
      ((run program "slices.sumSlice" [Value.slice p0]).run m)
      ((fun v => ((Value.int false 32 v), m)) <$> Slices.sumSlice a0) := by
    rw [run_of_lookup (show program.lookup "slices.sumSlice" = some source_19 from lookup_sumSlice)]
    exact sumSlice_step (run program) p0 m hwf a0 m0 r0
  rw [raw_run_eq (n := "slices.sumSlice") (by decide) [Value.slice p0]]
  exact h

/-- `slices.sumZ`, as exported. -/
theorem sumZ_raw (p0 : Zig.Ptr) (m : Zig.Mem) :
    ((run rawProgram "slices.sumZ" [(Value.ptr p0)]).run m).run = some (.error .illegal) ∨
      Lean.Order.PartialOrder.rel ((run rawProgram "slices.sumZ" [(Value.ptr p0)]).run m)
      ((fun r => ((Value.int false 32 r.1), r.2)) <$> (Slices.sumZ p0).run m) := by
  have h : (run program "slices.sumZ" [(Value.ptr p0)]).run m =
      (fun r => ((Value.int false 32 r.1), r.2)) <$> (Slices.sumZ p0).run m := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact sumZ_run p0 m
  exact (RlM.ub_at (raw_run_ub (n := "slices.sumZ") (by decide) [(Value.ptr p0)]) m).imp id fun hr => h ▸ hr

/-- `slices.total`, as exported. -/
theorem total_raw (p0 : Zig.Ptr) (m : Zig.Mem) (hwf : m.ReadsWf) :
    RelN ReadErr false false ((run rawProgram "slices.total" [(Value.ptr p0)]).run m)
      ((fun r => ((Value.int false 32 r.1), r.2)) <$> (Slices.total p0).run m) := by
  have h : RelN ReadErr false false ((run program "slices.total" [(Value.ptr p0)]).run m)
      ((fun r => ((Value.int false 32 r.1), r.2)) <$> (Slices.total p0).run m) := by
    exact total_run p0 m hwf
  rw [raw_run_eq (n := "slices.total") (by decide) [(Value.ptr p0)]]
  exact h

end Slices.AirCert
