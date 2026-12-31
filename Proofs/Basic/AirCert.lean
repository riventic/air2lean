-- air2lean AIR semantics certificate (docs/air-semantics.md). Generated; do not edit.
import Air2Lean.SemView
import Air2Lean.SemLocals
import Air2Lean.CertEquations
import Air2Lean.PolicyTable
import Air2Lean.CertCallees
import Air2Lean.CertAnswers
import Air2Lean.SemStruct
import Proofs.Basic.Gen

set_option linter.unusedSimpArgs false

noncomputable section

namespace Basic.AirCert

open Air2Lean Air2Lean.Sem

/-! Certified: `basic.absDiff`, `basic.clampAdd`, `basic.classify`, `basic.scale`, `basic.sum`, `basic.tardiness`, `basic.totalWeightedTardiness`, `basic.weightedTardiness`

Outside the certificate fragment:

(none)

The Canon rewrites that fired on each function (`Raw.canonicalizeTraced`); a certificate
is over the canonical AIR, so they are trusted (docs/air-semantics.md §Canonicalization), but not
by a theorem about an exported function (`_raw`).
A rewrite is not listed where its actual input and output are natively bound (TRU-02) to a
generic theorem (`CanonCertificate.bound`, whose theorems docs/air-semantics.md
§Canonicalization lists); that binding is per function, and the program-level renaming
stays trusted:

* `basic.absDiff` trusted-Canon: none
* `basic.clampAdd` trusted-Canon: none
* `basic.classify` trusted-Canon: none
* `basic.scale` trusted-Canon: none
* `basic.sum` trusted-Canon: none
* `basic.tardiness` trusted-Canon: none
* `basic.totalWeightedTardiness` trusted-Canon: none
* `basic.weightedTardiness` trusted-Canon: none
-/

noncomputable def source_0 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_15_2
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
"cmov"
(@_root_.List.cons
@_root_.String
"cx8"
(@_root_.List.cons
@_root_.String
"fxsr"
(@_root_.List.cons
@_root_.String
"idivq_to_divl"
(@_root_.List.cons
@_root_.String
"macrofusion"
(@_root_.List.cons
@_root_.String
"mmx"
(@_root_.List.cons
@_root_.String
"nopl"
(@_root_.List.cons
@_root_.String
"slow_3ops_lea"
(@_root_.List.cons
@_root_.String
"slow_incdec"
(@_root_.List.cons
@_root_.String
"sse"
(@_root_.List.cons
@_root_.String
"sse2"
(@_root_.List.cons
@_root_.String
"vzeroupper"
(@_root_.List.cons
@_root_.String
"x87"
(@_root_.List.nil
@_root_.String))))))))))))))))
(@_root_.Option.some
@_root_.Bool
@_root_.Bool.false)
@_root_.Air2Lean.FloatSemantics.ieee)
"basic.absDiff"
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.Air2Lean.Op.cmp
@_root_.Air2Lean.CmpOp.gt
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
(@_root_.Air2Lean.Op.condBr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3))))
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
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.arith
@_root_.Air2Lean.ArithOp.sub
@_root_.Air2Lean.Mode.checked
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.intCast
@_root_.Bool.true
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))))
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
@_root_.Air2Lean.Inst)))))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))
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
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.arith
@_root_.Air2Lean.ArithOp.sub
@_root_.Air2Lean.Mode.checked
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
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
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17)))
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
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.intCast
@_root_.Bool.true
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Ty
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.int
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 32)
(@_root_.instOfNatNat
(nat_lit 32))))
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
@_root_.Air2Lean.Ty.bool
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
"basic.absDiff"
(@_root_.Option.some
@_root_.String
"root")
"basic.absDiff"
(@_root_.Option.none
@_root_.String))
(@_root_.List.nil
@_root_.Air2Lean.Identity.Record)))
(@_root_.List.toArray
@_root_.Air2Lean.ExternDecl
(@_root_.List.nil
@_root_.Air2Lean.ExternDecl))
(@_root_.Option.some
@_root_.Air2Lean.ExportDecl
(@_root_.Air2Lean.ExportDecl.mk
"absDiff"
"x86_64_sysv"))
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
"[\"0.15.2\",\"x86_64-linux.5.10...6.16-gnu.2.31\",\"gnu\",\"x86_64\",[\"64bit\",\"cmov\",\"cx8\",\"fxsr\",\"idivq_to_divl\",\"macrofusion\",\"mmx\",\"nopl\",\"slow_3ops_lea\",\"slow_incdec\",\"sse\",\"sse2\",\"vzeroupper\",\"x87\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_15_2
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
"cmov"
(@_root_.List.cons
@_root_.String
"cx8"
(@_root_.List.cons
@_root_.String
"fxsr"
(@_root_.List.cons
@_root_.String
"idivq_to_divl"
(@_root_.List.cons
@_root_.String
"macrofusion"
(@_root_.List.cons
@_root_.String
"mmx"
(@_root_.List.cons
@_root_.String
"nopl"
(@_root_.List.cons
@_root_.String
"slow_3ops_lea"
(@_root_.List.cons
@_root_.String
"slow_incdec"
(@_root_.List.cons
@_root_.String
"sse"
(@_root_.List.cons
@_root_.String
"sse2"
(@_root_.List.cons
@_root_.String
"vzeroupper"
(@_root_.List.cons
@_root_.String
"x87"
(@_root_.List.nil
@_root_.String))))))))))))))))
(@_root_.Option.some
@_root_.Bool
@_root_.Bool.false)
@_root_.Air2Lean.FloatSemantics.ieee)
"basic.clampAdd"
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.arith
@_root_.Air2Lean.ArithOp.add
@_root_.Air2Lean.Mode.sat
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
@_root_.Air2Lean.Ty.noreturn
(@_root_.List.nil
@_root_.Air2Lean.Ty)))))
(@_root_.List.toArray
@_root_.Air2Lean.Layout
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
@_root_.Air2Lean.Layout)))))
(@_root_.List.toArray
@_root_.Air2Lean.Global
(@_root_.List.nil
@_root_.Air2Lean.Global))
(@_root_.List.toArray
@_root_.Air2Lean.Identity.Record
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"basic.clampAdd"
(@_root_.Option.some
@_root_.String
"root")
"basic.clampAdd"
(@_root_.Option.none
@_root_.String))
(@_root_.List.nil
@_root_.Air2Lean.Identity.Record)))
(@_root_.List.toArray
@_root_.Air2Lean.ExternDecl
(@_root_.List.nil
@_root_.Air2Lean.ExternDecl))
(@_root_.Option.some
@_root_.Air2Lean.ExportDecl
(@_root_.Air2Lean.ExportDecl.mk
"clampAdd"
"x86_64_sysv"))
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
"[\"0.15.2\",\"x86_64-linux.5.10...6.16-gnu.2.31\",\"gnu\",\"x86_64\",[\"64bit\",\"cmov\",\"cx8\",\"fxsr\",\"idivq_to_divl\",\"macrofusion\",\"mmx\",\"nopl\",\"slow_3ops_lea\",\"slow_incdec\",\"sse\",\"sse2\",\"vzeroupper\",\"x87\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_15_2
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
"cmov"
(@_root_.List.cons
@_root_.String
"cx8"
(@_root_.List.cons
@_root_.String
"fxsr"
(@_root_.List.cons
@_root_.String
"idivq_to_divl"
(@_root_.List.cons
@_root_.String
"macrofusion"
(@_root_.List.cons
@_root_.String
"mmx"
(@_root_.List.cons
@_root_.String
"nopl"
(@_root_.List.cons
@_root_.String
"slow_3ops_lea"
(@_root_.List.cons
@_root_.String
"slow_incdec"
(@_root_.List.cons
@_root_.String
"sse"
(@_root_.List.cons
@_root_.String
"sse2"
(@_root_.List.cons
@_root_.String
"vzeroupper"
(@_root_.List.cons
@_root_.String
"x87"
(@_root_.List.nil
@_root_.String))))))))))))))))
(@_root_.Option.some
@_root_.Bool
@_root_.Bool.false)
@_root_.Air2Lean.FloatSemantics.ieee)
"basic.classify"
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.switchBr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.List.toArray
@_root_.Air2Lean.SwitchCase
(@_root_.List.cons
@_root_.Air2Lean.SwitchCase
(@_root_.Air2Lean.SwitchCase.mk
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
@_root_.Air2Lean.Val)))
(@_root_.List.toArray
(@_root_.Prod
@_root_.Air2Lean.Val
@_root_.Air2Lean.Val)
(@_root_.List.nil
(@_root_.Prod
@_root_.Air2Lean.Val
@_root_.Air2Lean.Val)))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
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
(@_root_.List.nil
@_root_.Air2Lean.Inst))))
(@_root_.List.cons
@_root_.Air2Lean.SwitchCase
(@_root_.Air2Lean.SwitchCase.mk
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.nil
@_root_.Air2Lean.Val))
(@_root_.List.toArray
(@_root_.Prod
@_root_.Air2Lean.Val
@_root_.Air2Lean.Val)
(@_root_.List.cons
(@_root_.Prod
@_root_.Air2Lean.Val
@_root_.Air2Lean.Val)
(@_root_.Prod.mk
@_root_.Air2Lean.Val
@_root_.Air2Lean.Val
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
(nat_lit 1))))
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 9)
(@_root_.instOfNat
(nat_lit 9)))))
(@_root_.List.nil
(@_root_.Prod
@_root_.Air2Lean.Val
@_root_.Air2Lean.Val))))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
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
(@_root_.List.nil
@_root_.Air2Lean.Inst))))
(@_root_.List.nil
@_root_.Air2Lean.SwitchCase))))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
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
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
@_root_.Air2Lean.Ty.noreturn
(@_root_.List.nil
@_root_.Air2Lean.Ty)))))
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
@_root_.Air2Lean.Layout)))))
(@_root_.List.toArray
@_root_.Air2Lean.Global
(@_root_.List.nil
@_root_.Air2Lean.Global))
(@_root_.List.toArray
@_root_.Air2Lean.Identity.Record
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"basic.classify"
(@_root_.Option.some
@_root_.String
"root")
"basic.classify"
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
"[\"0.15.2\",\"x86_64-linux.5.10...6.16-gnu.2.31\",\"gnu\",\"x86_64\",[\"64bit\",\"cmov\",\"cx8\",\"fxsr\",\"idivq_to_divl\",\"macrofusion\",\"mmx\",\"nopl\",\"slow_3ops_lea\",\"slow_incdec\",\"sse\",\"sse2\",\"vzeroupper\",\"x87\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_15_2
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
"cmov"
(@_root_.List.cons
@_root_.String
"cx8"
(@_root_.List.cons
@_root_.String
"fxsr"
(@_root_.List.cons
@_root_.String
"idivq_to_divl"
(@_root_.List.cons
@_root_.String
"macrofusion"
(@_root_.List.cons
@_root_.String
"mmx"
(@_root_.List.cons
@_root_.String
"nopl"
(@_root_.List.cons
@_root_.String
"slow_3ops_lea"
(@_root_.List.cons
@_root_.String
"slow_incdec"
(@_root_.List.cons
@_root_.String
"sse"
(@_root_.List.cons
@_root_.String
"sse2"
(@_root_.List.cons
@_root_.String
"vzeroupper"
(@_root_.List.cons
@_root_.String
"x87"
(@_root_.List.nil
@_root_.String))))))))))))))))
(@_root_.Option.some
@_root_.Bool
@_root_.Bool.false)
@_root_.Air2Lean.FloatSemantics.ieee)
"basic.scale"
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
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.intCast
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.arith
@_root_.Air2Lean.ArithOp.mul
@_root_.Air2Lean.Mode.checked
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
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
(@_root_.List.nil
@_root_.Air2Lean.Global))
(@_root_.List.toArray
@_root_.Air2Lean.Identity.Record
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"basic.scale"
(@_root_.Option.some
@_root_.String
"root")
"basic.scale"
(@_root_.Option.none
@_root_.String))
(@_root_.List.nil
@_root_.Air2Lean.Identity.Record)))
(@_root_.List.toArray
@_root_.Air2Lean.ExternDecl
(@_root_.List.nil
@_root_.Air2Lean.ExternDecl))
(@_root_.Option.some
@_root_.Air2Lean.ExportDecl
(@_root_.Air2Lean.ExportDecl.mk
"scale"
"x86_64_sysv"))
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
"[\"0.15.2\",\"x86_64-linux.5.10...6.16-gnu.2.31\",\"gnu\",\"x86_64\",[\"64bit\",\"cmov\",\"cx8\",\"fxsr\",\"idivq_to_divl\",\"macrofusion\",\"mmx\",\"nopl\",\"slow_3ops_lea\",\"slow_incdec\",\"sse\",\"sse2\",\"vzeroupper\",\"x87\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_15_2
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
"cmov"
(@_root_.List.cons
@_root_.String
"cx8"
(@_root_.List.cons
@_root_.String
"fxsr"
(@_root_.List.cons
@_root_.String
"idivq_to_divl"
(@_root_.List.cons
@_root_.String
"macrofusion"
(@_root_.List.cons
@_root_.String
"mmx"
(@_root_.List.cons
@_root_.String
"nopl"
(@_root_.List.cons
@_root_.String
"slow_3ops_lea"
(@_root_.List.cons
@_root_.String
"slow_incdec"
(@_root_.List.cons
@_root_.String
"sse"
(@_root_.List.cons
@_root_.String
"sse2"
(@_root_.List.cons
@_root_.String
"vzeroupper"
(@_root_.List.cons
@_root_.String
"x87"
(@_root_.List.nil
@_root_.String))))))))))))))))
(@_root_.Option.some
@_root_.Bool
@_root_.Bool.false)
@_root_.Air2Lean.FloatSemantics.ieee)
"basic.sum"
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
(nat_lit 27)
(@_root_.instOfNatNat
(nat_lit 27)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"total")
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
(nat_lit 28)
(@_root_.instOfNatNat
(nat_lit 28)))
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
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
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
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
(nat_lit 29)
(@_root_.instOfNatNat
(nat_lit 29)))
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16)))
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))))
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
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17))))))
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))))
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
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
@_root_.Air2Lean.Val.void))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))))))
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
(nat_lit 21)
(@_root_.instOfNatNat
(nat_lit 21)))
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
(nat_lit 22)
(@_root_.instOfNatNat
(nat_lit 22)))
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))))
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
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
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
@_root_.Air2Lean.Ty.bool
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
"basic.sum"
(@_root_.Option.some
@_root_.String
"root")
"basic.sum"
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
"[\"0.15.2\",\"x86_64-linux.5.10...6.16-gnu.2.31\",\"gnu\",\"x86_64\",[\"64bit\",\"cmov\",\"cx8\",\"fxsr\",\"idivq_to_divl\",\"macrofusion\",\"mmx\",\"nopl\",\"slow_3ops_lea\",\"slow_incdec\",\"sse\",\"sse2\",\"vzeroupper\",\"x87\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_15_2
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
"cmov"
(@_root_.List.cons
@_root_.String
"cx8"
(@_root_.List.cons
@_root_.String
"fxsr"
(@_root_.List.cons
@_root_.String
"idivq_to_divl"
(@_root_.List.cons
@_root_.String
"macrofusion"
(@_root_.List.cons
@_root_.String
"mmx"
(@_root_.List.cons
@_root_.String
"nopl"
(@_root_.List.cons
@_root_.String
"slow_3ops_lea"
(@_root_.List.cons
@_root_.String
"slow_incdec"
(@_root_.List.cons
@_root_.String
"sse"
(@_root_.List.cons
@_root_.String
"sse2"
(@_root_.List.cons
@_root_.String
"vzeroupper"
(@_root_.List.cons
@_root_.String
"x87"
(@_root_.List.nil
@_root_.String))))))))))))))))
(@_root_.Option.some
@_root_.Bool
@_root_.Bool.false)
@_root_.Air2Lean.FloatSemantics.ieee)
"basic.tardiness"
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
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.cmp
@_root_.Air2Lean.CmpOp.gt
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.Air2Lean.Op.condBr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3))))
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
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.arith
@_root_.Air2Lean.ArithOp.sub
@_root_.Air2Lean.Mode.checked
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
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))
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
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))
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
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
@_root_.Air2Lean.Ty.bool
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
@_root_.Air2Lean.Layout))))))
(@_root_.List.toArray
@_root_.Air2Lean.Global
(@_root_.List.nil
@_root_.Air2Lean.Global))
(@_root_.List.toArray
@_root_.Air2Lean.Identity.Record
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"basic.tardiness"
(@_root_.Option.some
@_root_.String
"root")
"basic.tardiness"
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
"[\"0.15.2\",\"x86_64-linux.5.10...6.16-gnu.2.31\",\"gnu\",\"x86_64\",[\"64bit\",\"cmov\",\"cx8\",\"fxsr\",\"idivq_to_divl\",\"macrofusion\",\"mmx\",\"nopl\",\"slow_3ops_lea\",\"slow_incdec\",\"sse\",\"sse2\",\"vzeroupper\",\"x87\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_15_2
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
"cmov"
(@_root_.List.cons
@_root_.String
"cx8"
(@_root_.List.cons
@_root_.String
"fxsr"
(@_root_.List.cons
@_root_.String
"idivq_to_divl"
(@_root_.List.cons
@_root_.String
"macrofusion"
(@_root_.List.cons
@_root_.String
"mmx"
(@_root_.List.cons
@_root_.String
"nopl"
(@_root_.List.cons
@_root_.String
"slow_3ops_lea"
(@_root_.List.cons
@_root_.String
"slow_incdec"
(@_root_.List.cons
@_root_.String
"sse"
(@_root_.List.cons
@_root_.String
"sse2"
(@_root_.List.cons
@_root_.String
"vzeroupper"
(@_root_.List.cons
@_root_.String
"x87"
(@_root_.List.nil
@_root_.String))))))))))))))))
(@_root_.Option.some
@_root_.Bool
@_root_.Bool.false)
@_root_.Air2Lean.FloatSemantics.ieee)
"basic.totalWeightedTardiness"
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
(nat_lit 53)
(@_root_.instOfNatNat
(nat_lit 53)))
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
"cost")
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
(nat_lit 57)
(@_root_.instOfNatNat
(nat_lit 57)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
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
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.load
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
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
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12)))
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.bitcast
@_root_.Bool.false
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
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.Air2Lean.Op.cmp
@_root_.Air2Lean.CmpOp.lt
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12))))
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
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
(@_root_.Air2Lean.Op.load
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
(nat_lit 62)
(@_root_.instOfNatNat
(nat_lit 62)))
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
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
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.Air2Lean.Op.cmp
@_root_.Air2Lean.CmpOp.lt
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
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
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
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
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
(nat_lit 25)
(@_root_.instOfNatNat
(nat_lit 25)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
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
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17))))))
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
(nat_lit 63)
(@_root_.instOfNatNat
(nat_lit 63)))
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"basic.weightedTardiness"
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
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 26)
(@_root_.instOfNatNat
(nat_lit 26))))
(@_root_.List.nil
@_root_.Air2Lean.Val))))))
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
(@_root_.Air2Lean.Op.intCast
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
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))))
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
(@_root_.Air2Lean.Op.arith
@_root_.Air2Lean.ArithOp.add
@_root_.Air2Lean.Mode.checked
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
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
(nat_lit 29)
(@_root_.instOfNatNat
(nat_lit 29))))))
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))))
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
(nat_lit 32)
(@_root_.instOfNatNat
(nat_lit 32)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.load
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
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
(nat_lit 34)
(@_root_.instOfNatNat
(nat_lit 34)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.Air2Lean.Op.cmp
@_root_.Air2Lean.CmpOp.lt
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 32)
(@_root_.instOfNatNat
(nat_lit 32))))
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
(nat_lit 36)
(@_root_.instOfNatNat
(nat_lit 36)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.condBr
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 34)
(@_root_.instOfNatNat
(nat_lit 34))))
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
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 35)
(@_root_.instOfNatNat
(nat_lit 35)))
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
(nat_lit 38)
(@_root_.instOfNatNat
(nat_lit 38)))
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
(nat_lit 32)
(@_root_.instOfNatNat
(nat_lit 32))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 33)
(@_root_.instOfNatNat
(nat_lit 33))))
(@_root_.List.nil
@_root_.Air2Lean.Val))))))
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
(nat_lit 40)
(@_root_.instOfNatNat
(nat_lit 40)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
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
(nat_lit 41)
(@_root_.instOfNatNat
(nat_lit 41)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.Air2Lean.Op.structFieldVal
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 40)
(@_root_.instOfNatNat
(nat_lit 40))))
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
(nat_lit 68)
(@_root_.instOfNatNat
(nat_lit 68)))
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
(nat_lit 42)
(@_root_.instOfNatNat
(nat_lit 42)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.Air2Lean.Op.arith
@_root_.Air2Lean.ArithOp.add
@_root_.Air2Lean.Mode.checked
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 31)
(@_root_.instOfNatNat
(nat_lit 31))))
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
(nat_lit 43)
(@_root_.instOfNatNat
(nat_lit 43)))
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
(nat_lit 42)
(@_root_.instOfNatNat
(nat_lit 42))))))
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
(nat_lit 70)
(@_root_.instOfNatNat
(nat_lit 70)))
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
(nat_lit 71)
(@_root_.instOfNatNat
(nat_lit 71)))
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
(nat_lit 44)
(@_root_.instOfNatNat
(nat_lit 44)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.load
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
(nat_lit 72)
(@_root_.instOfNatNat
(nat_lit 72)))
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
(nat_lit 45)
(@_root_.instOfNatNat
(nat_lit 45)))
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
(nat_lit 44)
(@_root_.instOfNatNat
(nat_lit 44))))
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
(nat_lit 46)
(@_root_.instOfNatNat
(nat_lit 46)))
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
(nat_lit 45)
(@_root_.instOfNatNat
(nat_lit 45))))))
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
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
@_root_.Air2Lean.Val.void))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))))))))))))))))))))))))))))))))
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
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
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
(nat_lit 49)
(@_root_.instOfNatNat
(nat_lit 49)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.repeat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))))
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
(nat_lit 50)
(@_root_.instOfNatNat
(nat_lit 50)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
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
(nat_lit 74)
(@_root_.instOfNatNat
(nat_lit 74)))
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
(nat_lit 51)
(@_root_.instOfNatNat
(nat_lit 51)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 50)
(@_root_.instOfNatNat
(nat_lit 50))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Ty
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.ptr
"slice"
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11))))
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))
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
@_root_.Air2Lean.Ty.bool
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn (usize, usize) noreturn")
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.struct
"basic.Job"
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
"duration"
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
"due"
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
"weight"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn (basic.Job, u32) u32")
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
(@_root_.List.cons
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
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
"basic.totalWeightedTardiness"
(@_root_.Option.some
@_root_.String
"root")
"basic.totalWeightedTardiness"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"basic.Job"
(@_root_.Option.some
@_root_.String
"root")
"basic.Job"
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
"basic.weightedTardiness"
(@_root_.Option.some
@_root_.String
"root")
"basic.weightedTardiness"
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
"[\"0.15.2\",\"x86_64-linux.5.10...6.16-gnu.2.31\",\"gnu\",\"x86_64\",[\"64bit\",\"cmov\",\"cx8\",\"fxsr\",\"idivq_to_divl\",\"macrofusion\",\"mmx\",\"nopl\",\"slow_3ops_lea\",\"slow_incdec\",\"sse\",\"sse2\",\"vzeroupper\",\"x87\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_15_2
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
"cmov"
(@_root_.List.cons
@_root_.String
"cx8"
(@_root_.List.cons
@_root_.String
"fxsr"
(@_root_.List.cons
@_root_.String
"idivq_to_divl"
(@_root_.List.cons
@_root_.String
"macrofusion"
(@_root_.List.cons
@_root_.String
"mmx"
(@_root_.List.cons
@_root_.String
"nopl"
(@_root_.List.cons
@_root_.String
"slow_3ops_lea"
(@_root_.List.cons
@_root_.String
"slow_incdec"
(@_root_.List.cons
@_root_.String
"sse"
(@_root_.List.cons
@_root_.String
"sse2"
(@_root_.List.cons
@_root_.String
"vzeroupper"
(@_root_.List.cons
@_root_.String
"x87"
(@_root_.List.nil
@_root_.String))))))))))))))))
(@_root_.Option.some
@_root_.Bool
@_root_.Bool.false)
@_root_.Air2Lean.FloatSemantics.ieee)
"basic.weightedTardiness"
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.structFieldVal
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.arith
@_root_.Air2Lean.ArithOp.add
@_root_.Air2Lean.Mode.checked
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
"end")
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.structFieldVal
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"basic.tardiness"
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))
(@_root_.List.nil
@_root_.Air2Lean.Val))))))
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.Air2Lean.Op.structFieldVal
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16)))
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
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
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))))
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
(@_root_.Air2Lean.Op.arith
@_root_.Air2Lean.ArithOp.mul
@_root_.Air2Lean.Mode.checked
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5))))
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
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17)))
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
@_root_.Air2Lean.Inst))))))))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Ty
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.struct
"basic.Job"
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
"duration"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"due"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
(@_root_.List.cons
(@_root_.Prod
@_root_.String
@_root_.Nat)
(@_root_.Prod.mk
@_root_.String
@_root_.Nat
"weight"
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))
(@_root_.List.nil
(@_root_.Prod
@_root_.String
@_root_.Nat)))))))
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
(@_root_.Air2Lean.Ty.other
"fn (u32, u32) u32")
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
@_root_.Air2Lean.Ty.noreturn
(@_root_.List.nil
@_root_.Air2Lean.Ty))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Layout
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
(@_root_.List.cons
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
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
"basic.weightedTardiness"
(@_root_.Option.some
@_root_.String
"root")
"basic.weightedTardiness"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"basic.Job"
(@_root_.Option.some
@_root_.String
"root")
"basic.Job"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"basic.tardiness"
(@_root_.Option.some
@_root_.String
"root")
"basic.tardiness"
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
"[\"0.15.2\",\"x86_64-linux.5.10...6.16-gnu.2.31\",\"gnu\",\"x86_64\",[\"64bit\",\"cmov\",\"cx8\",\"fxsr\",\"idivq_to_divl\",\"macrofusion\",\"mmx\",\"nopl\",\"slow_3ops_lea\",\"slow_incdec\",\"sse\",\"sse2\",\"vzeroupper\",\"x87\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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
def program : _root_.Air2Lean.Program := { funcs := #[source_0, source_1, source_2, source_3, source_4, source_5, source_6, source_7], models := (@_root_.List.toArray
@_root_.Air2Lean.ModelBinding
(@_root_.List.nil
@_root_.Air2Lean.ModelBinding)) }

/-- The program has no registry model (`Sem.Models`). -/
instance : Models program := .empty rfl

/-- A number for each name that the step policies of `program` read (`Eval.nameCode`). -/
def policies_codes : List Nat :=
  [2102197793782846482574, 128747798051026358596754499, 8584757761656901874124831292140, 2163430103144099812657541953513044, 2611683233128904930179224161917852, 638578191068389967758619248359081740, 12152876063540079269039139463796241614359300840862258757, 13625256463353252709712879136679783590375275421779787880013914910030, 6199957048817306120353294712975058044451404407761006981716159337152272210592062576905323022092485624645938320637927528064183367381]

theorem policies_row_0 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_0
    ⟨2, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_1 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_1
    ⟨3, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_2 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_2
    ⟨4, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_3 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_3
    ⟨1, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_4 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_4
    ⟨0, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_5 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_5
    ⟨5, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_6 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_6
    ⟨7, false, false, false, false, [6], [], [8, 6, 8]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_7 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_7
    ⟨6, false, false, false, false, [5], [], [5]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

/-- The rows of the functions of `program`. -/
def policies_rows : List _root_.Air2Lean.Eval.Fn :=
  [⟨2, false, false, false, false, [], [], []⟩,
    ⟨3, false, false, false, false, [], [], []⟩,
    ⟨4, false, false, false, false, [], [], []⟩,
    ⟨1, false, false, false, false, [], [], []⟩,
    ⟨0, false, false, false, false, [], [], []⟩,
    ⟨5, false, false, false, false, [], [], []⟩,
    ⟨7, false, false, false, false, [6], [], [8, 6, 8]⟩,
    ⟨6, false, false, false, false, [5], [], [5]⟩]

theorem policies_table : _root_.Air2Lean.Eval.policies policies_codes.length policies_rows [] [] =
    [⟨false, false, false⟩,
      ⟨false, false, false⟩,
      ⟨false, false, false⟩,
      ⟨false, false, false⟩,
      ⟨false, false, false⟩,
      ⟨false, false, false⟩,
      ⟨false, false, false⟩,
      ⟨false, false, false⟩] :=
  _root_.Air2Lean.Eval.policies_of (by decide +kernel)

theorem policies_order : _root_.Air2Lean.Eval.increasing policies_codes = true := by decide +kernel

theorem policies_all : _root_.Air2Lean.Eval.Rows policies_codes (_root_.Air2Lean.Eval.refs program.funcs) program.funcs.toList policies_rows :=
  ⟨policies_row_0, policies_row_1, policies_row_2, policies_row_3, policies_row_4, policies_row_5, policies_row_6, policies_row_7, trivial⟩

theorem policies_names : (program.funcs.toList.map (·.name)).Nodup :=
  _root_.Air2Lean.Eval.names_nodup policies_order policies_all (by decide +kernel)

theorem policies : program.tickPolicies =
    #[("basic.absDiff", { loop := false, entry := false, frame := false }),
      ("basic.clampAdd", { loop := false, entry := false, frame := false }),
      ("basic.classify", { loop := false, entry := false, frame := false }),
      ("basic.scale", { loop := false, entry := false, frame := false }),
      ("basic.sum", { loop := false, entry := false, frame := false }),
      ("basic.tardiness", { loop := false, entry := false, frame := false }),
      ("basic.totalWeightedTardiness", { loop := false, entry := false, frame := false }),
      ("basic.weightedTardiness", { loop := false, entry := false, frame := false })] :=
  _root_.Air2Lean.Eval.tickPolicies_of policies_order rfl policies_all
    (by decide +kernel) (by decide +kernel) rfl policies_table

/-- The decoded canonical AIR of `basic.absDiff` in the original program. -/
def air_absDiff : _root_.Air2Lean.Func := source_0

theorem lookup_absDiff : program.lookup "basic.absDiff" = some air_absDiff :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 0 rfl rfl
theorem tick_absDiff : program.tickPolicy "basic.absDiff" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 0 rfl
theorem policy_absDiff : program.ticked "basic.absDiff" = false := congrArg _root_.Air2Lean.TickPolicy.loop tick_absDiff
theorem entry_absDiff : program.entryTicked "basic.absDiff" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_absDiff
theorem frame_absDiff : program.framed "basic.absDiff" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_absDiff

/-- The decoded canonical AIR of `basic.clampAdd` in the original program. -/
def air_clampAdd : _root_.Air2Lean.Func := source_1

theorem lookup_clampAdd : program.lookup "basic.clampAdd" = some air_clampAdd :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 1 rfl rfl
theorem tick_clampAdd : program.tickPolicy "basic.clampAdd" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 1 rfl
theorem policy_clampAdd : program.ticked "basic.clampAdd" = false := congrArg _root_.Air2Lean.TickPolicy.loop tick_clampAdd
theorem entry_clampAdd : program.entryTicked "basic.clampAdd" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_clampAdd
theorem frame_clampAdd : program.framed "basic.clampAdd" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_clampAdd

/-- The decoded canonical AIR of `basic.classify` in the original program. -/
def air_classify : _root_.Air2Lean.Func := source_2

theorem lookup_classify : program.lookup "basic.classify" = some air_classify :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 2 rfl rfl
theorem tick_classify : program.tickPolicy "basic.classify" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 2 rfl
theorem policy_classify : program.ticked "basic.classify" = false := congrArg _root_.Air2Lean.TickPolicy.loop tick_classify
theorem entry_classify : program.entryTicked "basic.classify" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_classify
theorem frame_classify : program.framed "basic.classify" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_classify

/-- The decoded canonical AIR of `basic.scale` in the original program. -/
def air_scale : _root_.Air2Lean.Func := source_3

theorem lookup_scale : program.lookup "basic.scale" = some air_scale :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 3 rfl rfl
theorem tick_scale : program.tickPolicy "basic.scale" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 3 rfl
theorem policy_scale : program.ticked "basic.scale" = false := congrArg _root_.Air2Lean.TickPolicy.loop tick_scale
theorem entry_scale : program.entryTicked "basic.scale" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_scale
theorem frame_scale : program.framed "basic.scale" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_scale

/-- The decoded canonical AIR of `basic.sum` in the original program. -/
def air_sum : _root_.Air2Lean.Func := source_4

theorem lookup_sum : program.lookup "basic.sum" = some air_sum :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 4 rfl rfl
theorem tick_sum : program.tickPolicy "basic.sum" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 4 rfl
theorem policy_sum : program.ticked "basic.sum" = false := congrArg _root_.Air2Lean.TickPolicy.loop tick_sum
theorem entry_sum : program.entryTicked "basic.sum" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_sum
theorem frame_sum : program.framed "basic.sum" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_sum

/-- The decoded canonical AIR of `basic.tardiness` in the original program. -/
def air_tardiness : _root_.Air2Lean.Func := source_5

theorem lookup_tardiness : program.lookup "basic.tardiness" = some air_tardiness :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 5 rfl rfl
theorem tick_tardiness : program.tickPolicy "basic.tardiness" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 5 rfl
theorem policy_tardiness : program.ticked "basic.tardiness" = false := congrArg _root_.Air2Lean.TickPolicy.loop tick_tardiness
theorem entry_tardiness : program.entryTicked "basic.tardiness" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_tardiness
theorem frame_tardiness : program.framed "basic.tardiness" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_tardiness

/-- The decoded canonical AIR of `basic.totalWeightedTardiness` in the original program. -/
def air_totalWeightedTardiness : _root_.Air2Lean.Func := source_6

theorem lookup_totalWeightedTardiness : program.lookup "basic.totalWeightedTardiness" = some air_totalWeightedTardiness :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 6 rfl rfl
theorem tick_totalWeightedTardiness : program.tickPolicy "basic.totalWeightedTardiness" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 6 rfl
theorem policy_totalWeightedTardiness : program.ticked "basic.totalWeightedTardiness" = false := congrArg _root_.Air2Lean.TickPolicy.loop tick_totalWeightedTardiness
theorem entry_totalWeightedTardiness : program.entryTicked "basic.totalWeightedTardiness" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_totalWeightedTardiness
theorem frame_totalWeightedTardiness : program.framed "basic.totalWeightedTardiness" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_totalWeightedTardiness

/-- The decoded canonical AIR of `basic.weightedTardiness` in the original program. -/
def air_weightedTardiness : _root_.Air2Lean.Func := source_7

theorem lookup_weightedTardiness : program.lookup "basic.weightedTardiness" = some air_weightedTardiness :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 7 rfl rfl
theorem tick_weightedTardiness : program.tickPolicy "basic.weightedTardiness" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 7 rfl
theorem policy_weightedTardiness : program.ticked "basic.weightedTardiness" = false := congrArg _root_.Air2Lean.TickPolicy.loop tick_weightedTardiness
theorem entry_weightedTardiness : program.entryTicked "basic.weightedTardiness" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_weightedTardiness
theorem frame_weightedTardiness : program.framed "basic.weightedTardiness" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_weightedTardiness

theorem air_absDiff_slots : slotsOf air_absDiff = [] := slotsOf_flat 3 (by decide +kernel)
attribute [local air_sem ↓] air_absDiff_slots

theorem air_clampAdd_slots : slotsOf air_clampAdd = [] := slotsOf_flat 1 (by decide +kernel)
attribute [local air_sem ↓] air_clampAdd_slots

theorem air_classify_slots : slotsOf air_classify = [] := slotsOf_flat 3 (by decide +kernel)
attribute [local air_sem ↓] air_classify_slots

theorem air_scale_slots : slotsOf air_scale = [] := slotsOf_flat 1 (by decide +kernel)
attribute [local air_sem ↓] air_scale_slots

theorem air_sum_name : air_sum.name = "basic.sum" := rfl
theorem air_sum_dialect : air_sum.dialect = { version := Air2Lean.ZigVersion.v0_15_2, arch := "x86_64", os := "linux", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["64bit", "cmov", "cx8", "fxsr", "idivq_to_divl", "macrofusion", "mmx", "nopl", "slow_3ops_lea", "slow_incdec", "sse", "sse2", "vzeroupper", "x87"], linkLibc := (some false), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_sum_body : air_sum.body =
  #[⟨0, 0, (.arg 0)⟩,
    ⟨26, 2, (.line 2)⟩,
    ⟨1, 3, .alloc⟩,
    ⟨2, 2, (.store (.inst 1) (.int 1 (0 : Int)))⟩,
    ⟨27, 2, (.dbg (some "total") (some (.inst 1)))⟩,
    ⟨3, 4, .alloc⟩,
    ⟨4, 2, (.store (.inst 3) (.int 5 (0 : Int)))⟩,
    ⟨28, 2, (.line 3)⟩,
    ⟨5, 5, (.sliceLen (.inst 0))⟩,
    ⟨6, 2, (.block #[⟨7, 6, (.loop #[⟨8, 5, (.load (.inst 3))⟩,
    ⟨9, 2, (.block #[⟨10, 1, (.bitcast false (.inst 8))⟩,
    ⟨11, 1, (.bitcast false (.inst 5))⟩,
    ⟨12, 7, (.cmp .lt (.inst 10) (.inst 11))⟩,
    ⟨13, 6, (.condBr (.inst 12) #[⟨14, 8, (.sliceElemVal (.inst 0) (.inst 8))⟩,
    ⟨29, 2, (.dbg (some "x") (some (.inst 14)))⟩,
    ⟨30, 2, (.line 3)⟩,
    ⟨15, 1, (.load (.inst 1))⟩,
    ⟨16, 1, (.intCast false (.inst 14))⟩,
    ⟨31, 2, (.line 3)⟩,
    ⟨17, 1, (.arith .add .checked (.inst 15) (.inst 16))⟩,
    ⟨18, 2, (.store (.inst 1) (.inst 17))⟩,
    ⟨32, 2, (.line 3)⟩,
    ⟨33, 2, (.dbg none none)⟩,
    ⟨19, 6, (.br 9 .void)⟩] #[⟨20, 6, (.br 6 .void)⟩])⟩])⟩,
    ⟨21, 5, (.arith .add .unchecked (.inst 8) (.int 5 (1 : Int)))⟩,
    ⟨22, 2, (.store (.inst 3) (.inst 21))⟩,
    ⟨23, 6, (.repeat 7)⟩])⟩])⟩,
    ⟨34, 2, (.line 4)⟩,
    ⟨24, 1, (.load (.inst 1))⟩,
    ⟨35, 2, (.line 4)⟩,
    ⟨25, 6, (.ret (.inst 24))⟩] := rfl
theorem air_sum_types : air_sum.types = #[(.ptr "slice" true 8), (.int false 64), .void, (.ptr "one" false 1), (.ptr "one" false 5), (.int false 64), .noreturn, .bool, (.int false 32)] := rfl
theorem air_sum_layouts : air_sum.layouts = #[{ size := (some 16), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_sum_params : air_sum.params = #[0] := rfl
theorem air_sum_abiCalls : air_sum.abiCalls = #[] := (rfl)
theorem air_sum_ioModel : air_sum.ioModel = .std := rfl
attribute [local air_sem] air_sum_name air_sum_dialect air_sum_body air_sum_types air_sum_layouts air_sum_params air_sum_abiCalls air_sum_ioModel


theorem air_sum_slots : slotsOf air_sum = [] := slotsOf_flat 5 (by decide +kernel)
theorem air_sum_reg1 : regAlloc air_sum 1 3 = true := regAlloc_flat 5 (by decide +kernel)
theorem air_sum_reg3 : regAlloc air_sum 3 4 = true := regAlloc_flat 5 (by decide +kernel)
attribute [local air_sem ↓] air_sum_slots air_sum_reg1 air_sum_reg3
attribute [local air_sem] air_sum_reg1 air_sum_reg3

theorem air_tardiness_slots : slotsOf air_tardiness = [] := slotsOf_flat 3 (by decide +kernel)
attribute [local air_sem ↓] air_tardiness_slots

instance : Zig.Enc Job :=
  Zig.Enc.record 12 4 (fun (v : Job) => (v.duration, v.due, v.weight)) (fun t => ({ duration := t.1, due := t.2.1, weight := t.2.2 } : Job)) (Zig.Enc.Parts.cons 0 (inferInstance : Zig.Enc (BitVec 32)) (Zig.Enc.Parts.cons 4 (inferInstance : Zig.Enc (BitVec 32)) (Zig.Enc.Parts.last 8 (inferInstance : Zig.Enc (BitVec 8)))))

/-- struct `basic.Job`: the aggregate of its fields' values, and the structure of an aggregate. -/
abbrev struct_basic'Job : Type := Basic.Job
def struct_basic'Job.enc (v : struct_basic'Job) : Value := (.aggCons (Value.int false 32 v.duration) (.aggCons (Value.int false 32 v.due) (.aggCons (Value.int false 8 v.weight) .aggNil)))
def struct_basic'Job.dec (v : Value) : struct_basic'Job := { duration := (Value.toBV 32 v.first), due := (Value.toBV 32 v.rest.first), weight := (Value.toBV 8 v.rest.rest.first) }
attribute [local air_sem] struct_basic'Job.enc struct_basic'Job.dec

theorem air_totalWeightedTardiness_name : air_totalWeightedTardiness.name = "basic.totalWeightedTardiness" := rfl
theorem air_totalWeightedTardiness_dialect : air_totalWeightedTardiness.dialect = { version := Air2Lean.ZigVersion.v0_15_2, arch := "x86_64", os := "linux", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["64bit", "cmov", "cx8", "fxsr", "idivq_to_divl", "macrofusion", "mmx", "nopl", "slow_3ops_lea", "slow_incdec", "sse", "sse2", "vzeroupper", "x87"], linkLibc := (some false), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_totalWeightedTardiness_body : air_totalWeightedTardiness.body =
  #[⟨0, 0, (.arg 0)⟩,
    ⟨52, 2, (.line 2)⟩,
    ⟨1, 3, .alloc⟩,
    ⟨2, 2, (.store (.inst 1) (.int 4 (0 : Int)))⟩,
    ⟨53, 2, (.dbg (some "t") (some (.inst 1)))⟩,
    ⟨54, 2, (.line 3)⟩,
    ⟨3, 5, .alloc⟩,
    ⟨4, 2, (.store (.inst 3) (.int 1 (0 : Int)))⟩,
    ⟨55, 2, (.dbg (some "cost") (some (.inst 3)))⟩,
    ⟨56, 2, (.line 4)⟩,
    ⟨5, 6, .alloc⟩,
    ⟨6, 2, (.store (.inst 5) (.int 7 (0 : Int)))⟩,
    ⟨57, 2, (.dbg (some "i") (some (.inst 5)))⟩,
    ⟨7, 2, (.block #[⟨8, 8, (.loop #[⟨9, 2, (.block #[⟨58, 2, (.line 5)⟩,
    ⟨10, 7, (.load (.inst 5))⟩,
    ⟨59, 2, (.line 5)⟩,
    ⟨11, 7, (.sliceLen (.inst 0))⟩,
    ⟨12, 1, (.bitcast false (.inst 10))⟩,
    ⟨13, 1, (.bitcast false (.inst 11))⟩,
    ⟨14, 9, (.cmp .lt (.inst 12) (.inst 13))⟩,
    ⟨15, 8, (.condBr (.inst 14) #[⟨60, 2, (.line 6)⟩,
    ⟨16, 1, (.load (.inst 3))⟩,
    ⟨61, 2, (.line 6)⟩,
    ⟨17, 7, (.load (.inst 5))⟩,
    ⟨62, 2, (.line 6)⟩,
    ⟨18, 7, (.sliceLen (.inst 0))⟩,
    ⟨19, 9, (.cmp .lt (.inst 17) (.inst 18))⟩,
    ⟨20, 2, (.block #[⟨21, 8, (.condBr (.inst 19) #[⟨22, 8, (.br 20 .void)⟩] #[⟨23, 8, (.call (.func "debug.FullPanic((function 'defaultPanic')).outOfBounds" true none) #[(.inst 17), (.inst 18)])⟩,
    ⟨24, 8, .unreach⟩])⟩])⟩,
    ⟨25, 11, (.sliceElemVal (.inst 0) (.inst 17))⟩,
    ⟨26, 4, (.load (.inst 1))⟩,
    ⟨63, 2, (.line 6)⟩,
    ⟨27, 4, (.call (.func "basic.weightedTardiness" false none) #[(.inst 25), (.inst 26)])⟩,
    ⟨28, 1, (.intCast false (.inst 27))⟩,
    ⟨64, 2, (.line 6)⟩,
    ⟨29, 1, (.arith .add .checked (.inst 16) (.inst 28))⟩,
    ⟨30, 2, (.store (.inst 3) (.inst 29))⟩,
    ⟨65, 2, (.line 7)⟩,
    ⟨31, 4, (.load (.inst 1))⟩,
    ⟨32, 7, (.load (.inst 5))⟩,
    ⟨66, 2, (.line 7)⟩,
    ⟨33, 7, (.sliceLen (.inst 0))⟩,
    ⟨34, 9, (.cmp .lt (.inst 32) (.inst 33))⟩,
    ⟨35, 2, (.block #[⟨36, 8, (.condBr (.inst 34) #[⟨37, 8, (.br 35 .void)⟩] #[⟨38, 8, (.call (.func "debug.FullPanic((function 'defaultPanic')).outOfBounds" true none) #[(.inst 32), (.inst 33)])⟩,
    ⟨39, 8, .unreach⟩])⟩])⟩,
    ⟨40, 11, (.sliceElemVal (.inst 0) (.inst 32))⟩,
    ⟨67, 2, (.line 7)⟩,
    ⟨41, 4, (.structFieldVal (.inst 40) 0)⟩,
    ⟨68, 2, (.line 7)⟩,
    ⟨42, 4, (.arith .add .checked (.inst 31) (.inst 41))⟩,
    ⟨43, 2, (.store (.inst 1) (.inst 42))⟩,
    ⟨69, 2, (.line 8)⟩,
    ⟨70, 2, (.dbg none none)⟩,
    ⟨71, 2, (.line 5)⟩,
    ⟨44, 7, (.load (.inst 5))⟩,
    ⟨72, 2, (.line 5)⟩,
    ⟨45, 7, (.arith .add .checked (.inst 44) (.int 7 (1 : Int)))⟩,
    ⟨46, 2, (.store (.inst 5) (.inst 45))⟩,
    ⟨47, 8, (.br 9 .void)⟩] #[⟨48, 8, (.br 7 .void)⟩])⟩])⟩,
    ⟨49, 8, (.repeat 8)⟩])⟩])⟩,
    ⟨73, 2, (.line 9)⟩,
    ⟨50, 1, (.load (.inst 3))⟩,
    ⟨74, 2, (.line 9)⟩,
    ⟨51, 8, (.ret (.inst 50))⟩] := rfl
theorem air_totalWeightedTardiness_types : air_totalWeightedTardiness.types = #[(.ptr "slice" true 11), (.int false 64), .void, (.ptr "one" false 4), (.int false 32), (.ptr "one" false 1), (.ptr "one" false 7), (.int false 64), .noreturn, .bool, (.other "fn (usize, usize) noreturn"), (.struct "basic.Job" "auto" #[("duration", 4), ("due", 4), ("weight", 13)]), (.other "fn (basic.Job, u32) u32"), (.int false 8)] := rfl
theorem air_totalWeightedTardiness_layouts : air_totalWeightedTardiness.layouts = #[{ size := (some 16), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 12), align := (some 4), offsets := #[0, 4, 8], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_totalWeightedTardiness_params : air_totalWeightedTardiness.params = #[0] := rfl
theorem air_totalWeightedTardiness_abiCalls : air_totalWeightedTardiness.abiCalls = #[] := (rfl)
theorem air_totalWeightedTardiness_ioModel : air_totalWeightedTardiness.ioModel = .std := rfl
attribute [local air_sem] air_totalWeightedTardiness_name air_totalWeightedTardiness_dialect air_totalWeightedTardiness_body air_totalWeightedTardiness_types air_totalWeightedTardiness_layouts air_totalWeightedTardiness_params air_totalWeightedTardiness_abiCalls air_totalWeightedTardiness_ioModel

theorem air_totalWeightedTardiness_stored11 (n : Nat) :
    Stored air_totalWeightedTardiness.noBody (n + 2) 11 struct_basic'Job.enc (inferInstance : Zig.Enc struct_basic'Job) :=
  ((Stored.struct (f := air_totalWeightedTardiness.noBody) (n := n + 1) (t := 11) (toFields := (fun v : struct_basic'Job => (v.duration, v.due, v.weight))) (ofFields := (fun t : (BitVec 32) × (BitVec 32) × (BitVec 8) => ({ duration := t.1, due := t.2.1, weight := t.2.2 } : struct_basic'Job))) (fields := #[("duration", 4), ("due", 4), ("weight", 13)]) (l := { size := (some 12), align := (some 4), offsets := #[0, 4, 8], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }) rfl rfl rfl rfl rfl rfl (fun _ => rfl) (StoredFields.cons (Stored.int (f := air_totalWeightedTardiness.noBody) (n := n + 0) (t := 4) (s := false) (w := 32) rfl rfl) (StoredFields.cons (Stored.int (f := air_totalWeightedTardiness.noBody) (n := n + 0) (t := 4) (s := false) (w := 32) rfl rfl) (StoredFields.last (Stored.int (f := air_totalWeightedTardiness.noBody) (n := n + 0) (t := 13) (s := false) (w := 8) rfl rfl))))) : _)
theorem air_totalWeightedTardiness_load11 (p : Zig.Ptr) (al : Nat) : loadEnc air_totalWeightedTardiness 11 p al = (fun v => struct_basic'Job.enc v) <$> Zig.load struct_basic'Job al p :=
  Stored.loadEnc (air_totalWeightedTardiness_stored11 13) (encFor_dict rfl rfl rfl) p al
attribute [local air_sem ↓] air_totalWeightedTardiness_load11

theorem air_totalWeightedTardiness_slots : slotsOf air_totalWeightedTardiness = [] := slotsOf_flat 7 (by decide +kernel)
theorem air_totalWeightedTardiness_reg1 : regAlloc air_totalWeightedTardiness 1 3 = true := regAlloc_flat 7 (by decide +kernel)
theorem air_totalWeightedTardiness_reg3 : regAlloc air_totalWeightedTardiness 3 5 = true := regAlloc_flat 7 (by decide +kernel)
theorem air_totalWeightedTardiness_reg5 : regAlloc air_totalWeightedTardiness 5 6 = true := regAlloc_flat 7 (by decide +kernel)
attribute [local air_sem ↓] air_totalWeightedTardiness_slots air_totalWeightedTardiness_reg1 air_totalWeightedTardiness_reg3 air_totalWeightedTardiness_reg5
attribute [local air_sem] air_totalWeightedTardiness_reg1 air_totalWeightedTardiness_reg3 air_totalWeightedTardiness_reg5

theorem air_weightedTardiness_name : air_weightedTardiness.name = "basic.weightedTardiness" := rfl
theorem air_weightedTardiness_dialect : air_weightedTardiness.dialect = { version := Air2Lean.ZigVersion.v0_15_2, arch := "x86_64", os := "linux", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["64bit", "cmov", "cx8", "fxsr", "idivq_to_divl", "macrofusion", "mmx", "nopl", "slow_3ops_lea", "slow_incdec", "sse", "sse2", "vzeroupper", "x87"], linkLibc := (some false), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_weightedTardiness_body : air_weightedTardiness.body =
  #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 1, (.arg 1)⟩,
    ⟨10, 2, (.line 2)⟩,
    ⟨2, 1, (.structFieldVal (.inst 0) 0)⟩,
    ⟨11, 2, (.line 2)⟩,
    ⟨3, 1, (.arith .add .checked (.inst 1) (.inst 2))⟩,
    ⟨12, 2, (.dbg (some "end") (some (.inst 3)))⟩,
    ⟨13, 2, (.line 3)⟩,
    ⟨4, 1, (.structFieldVal (.inst 0) 1)⟩,
    ⟨14, 2, (.line 3)⟩,
    ⟨5, 1, (.call (.func "basic.tardiness" false none) #[(.inst 3), (.inst 4)])⟩,
    ⟨15, 2, (.line 3)⟩,
    ⟨6, 4, (.structFieldVal (.inst 0) 2)⟩,
    ⟨16, 2, (.line 3)⟩,
    ⟨7, 1, (.intCast false (.inst 6))⟩,
    ⟨8, 1, (.arith .mul .checked (.inst 5) (.inst 7))⟩,
    ⟨17, 2, (.line 3)⟩,
    ⟨9, 5, (.ret (.inst 8))⟩] := rfl
theorem air_weightedTardiness_types : air_weightedTardiness.types = #[(.struct "basic.Job" "auto" #[("duration", 1), ("due", 1), ("weight", 4)]), (.int false 32), .void, (.other "fn (u32, u32) u32"), (.int false 8), .noreturn] := rfl
theorem air_weightedTardiness_layouts : air_weightedTardiness.layouts = #[{ size := (some 12), align := (some 4), offsets := #[0, 4, 8], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_weightedTardiness_params : air_weightedTardiness.params = #[0, 1] := rfl
theorem air_weightedTardiness_abiCalls : air_weightedTardiness.abiCalls = #[] := (rfl)
theorem air_weightedTardiness_ioModel : air_weightedTardiness.ioModel = .std := rfl
attribute [local air_sem] air_weightedTardiness_name air_weightedTardiness_dialect air_weightedTardiness_body air_weightedTardiness_types air_weightedTardiness_layouts air_weightedTardiness_params air_weightedTardiness_abiCalls air_weightedTardiness_ioModel

theorem air_weightedTardiness_typed0 (n : Nat) : Typed air_weightedTardiness (n + 2) 0 struct_basic'Job.enc struct_basic'Job.dec :=
  ((Typed.struct (f := air_weightedTardiness) (n := n + 1) (t := 0) (toFields := (fun v : struct_basic'Job => (v.duration, v.due, v.weight))) (ofFields := (fun t : (BitVec 32) × (BitVec 32) × (BitVec 8) => ({ duration := t.1, due := t.2.1, weight := t.2.2 } : struct_basic'Job))) (fields := #[("duration", 1), ("due", 1), ("weight", 4)]) rfl rfl (fun _ => rfl) (TypedFields.cons (Typed.int (f := air_weightedTardiness) (n := n + 0) (t := 1) (s := false) (w := 32) rfl) (TypedFields.cons (Typed.int (f := air_weightedTardiness) (n := n + 0) (t := 1) (s := false) (w := 32) rfl) (TypedFields.last (Typed.int (f := air_weightedTardiness) (n := n + 0) (t := 4) (s := false) (w := 8) rfl))))) : _)
theorem air_weightedTardiness_ok0 (w : Value) (h : Encodes struct_basic'Job.enc struct_basic'Job.dec w) : valOkIn air_weightedTardiness (air_weightedTardiness.types.size + 1) 0 w = true :=
  (air_weightedTardiness_typed0 5).ok_of h
attribute [local air_sem ↓] air_weightedTardiness_ok0

theorem air_weightedTardiness_slots : slotsOf air_weightedTardiness = [] := slotsOf_flat 1 (by decide +kernel)
attribute [local air_sem ↓] air_weightedTardiness_slots

theorem plain_0 : plain .std ["basic.tardiness", "basic.weightedTardiness"] = true := by decide +kernel
theorem callee_0 : panicOf? "basic.tardiness" = none := (plain_at plain_0 0 rfl).1
theorem bound_0 : boundStdFn? "basic.tardiness" .std = none := (plain_at plain_0 0 rfl).2
theorem callee_1 : panicOf? "debug.FullPanic((function 'defaultPanic')).outOfBounds" = some .outOfBounds := rfl
theorem callee_2 : panicOf? "basic.weightedTardiness" = none := (plain_at plain_0 1 rfl).1
theorem bound_2 : boundStdFn? "basic.weightedTardiness" .std = none := (plain_at plain_0 1 rfl).2

/-- The certified functions, by fully qualified name. -/
def table : Table := [
  "basic.absDiff",
  "basic.clampAdd",
  "basic.classify",
  "basic.scale",
  "basic.tardiness",
  "basic.weightedTardiness"]

def genArms : List (String × (List Value → Zig.MemM Value)) := [
  ("basic.absDiff", fun args =>
    StateT.lift ((fun v => (Value.int false 32 v)) <$> Basic.absDiff ((args.getD 0 .void).toBV 32) ((args.getD 1 .void).toBV 32))),
  ("basic.clampAdd", fun args =>
    StateT.lift ((fun v => (Value.int false 16 v)) <$> Basic.clampAdd ((args.getD 0 .void).toBV 16) ((args.getD 1 .void).toBV 16))),
  ("basic.classify", fun args =>
    StateT.lift ((fun v => (Value.int false 8 v)) <$> Basic.classify ((args.getD 0 .void).toBV 8))),
  ("basic.scale", fun args =>
    StateT.lift ((fun v => (Value.int false 32 v)) <$> Basic.scale ((args.getD 0 .void).toBV 32) ((args.getD 1 .void).toBV 8))),
  ("basic.tardiness", fun args =>
    StateT.lift ((fun v => (Value.int false 32 v)) <$> Basic.tardiness ((args.getD 0 .void).toBV 32) ((args.getD 1 .void).toBV 32))),
  ("basic.weightedTardiness", fun args =>
    StateT.lift ((fun v => (Value.int false 32 v)) <$> Basic.weightedTardiness (struct_basic'Job.dec (args.getD 0 .void)) ((args.getD 1 .void).toBV 32)))]

theorem gen_names : (genArms.map (·.1)).Nodup :=
  names_of (names := ["basic.absDiff", "basic.clampAdd", "basic.classify", "basic.scale", "basic.tardiness", "basic.weightedTardiness"]) rfl (by decide +kernel)

/-- The generated definitions as a call oracle (arguments decoded by type). -/
def gen : Oracle := answer (fun _ _ => StateT.lift stuck) genArms

@[local air_sem] theorem gen_at_0 (args : List Value) : gen "basic.absDiff" args =
    StateT.lift ((fun v => (Value.int false 32 v)) <$> Basic.absDiff ((args.getD 0 .void).toBV 32) ((args.getD 1 .void).toBV 32)) :=
  answer_at gen_names 0 rfl args
@[local air_sem] theorem gen_at_1 (args : List Value) : gen "basic.clampAdd" args =
    StateT.lift ((fun v => (Value.int false 16 v)) <$> Basic.clampAdd ((args.getD 0 .void).toBV 16) ((args.getD 1 .void).toBV 16)) :=
  answer_at gen_names 1 rfl args
@[local air_sem] theorem gen_at_2 (args : List Value) : gen "basic.classify" args =
    StateT.lift ((fun v => (Value.int false 8 v)) <$> Basic.classify ((args.getD 0 .void).toBV 8)) :=
  answer_at gen_names 2 rfl args
@[local air_sem] theorem gen_at_3 (args : List Value) : gen "basic.scale" args =
    StateT.lift ((fun v => (Value.int false 32 v)) <$> Basic.scale ((args.getD 0 .void).toBV 32) ((args.getD 1 .void).toBV 8)) :=
  answer_at gen_names 3 rfl args
@[local air_sem] theorem gen_at_4 (args : List Value) : gen "basic.tardiness" args =
    StateT.lift ((fun v => (Value.int false 32 v)) <$> Basic.tardiness ((args.getD 0 .void).toBV 32) ((args.getD 1 .void).toBV 32)) :=
  answer_at gen_names 4 rfl args
@[local air_sem] theorem gen_at_5 (args : List Value) : gen "basic.weightedTardiness" args =
    StateT.lift ((fun v => (Value.int false 32 v)) <$> Basic.weightedTardiness (struct_basic'Job.dec (args.getD 0 .void)) ((args.getD 1 .void).toBV 32)) :=
  answer_at gen_names 5 rfl args

set_option maxHeartbeats 600000 in
/-- `basic.absDiff`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem absDiff_step (call : Oracle) (p0 : BitVec 32) (p1 : BitVec 32) (m : Zig.Mem) :
    (execFunc program call air_absDiff [(Value.int true 32 p0), (Value.int true 32 p1)]).run m =
      (fun v => ((Value.int false 32 v), m)) <$> Basic.absDiff p0 p1 := by
  conv => rhs; rw [Basic.absDiff]
  simp (maxSteps := 2000000) only [air_absDiff, air_sem, policy_absDiff, entry_absDiff, frame_absDiff, source_0]

theorem absDiff_fix (args : List Value)
    (h : argsOk air_absDiff air_absDiff.params.toList args = true) :
    execFunc program gen air_absDiff args = gen "basic.absDiff" args := by
  replace h : argsOk air_absDiff [0, 0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain ⟨v1, args, rfl, h1, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOk (.int true 32) v0 = true := h0
  rw [valOk_int h0]
  replace h1 : valOk (.int true 32) v1 = true := h1
  rw [valOk_int h1]
  refine StateT.ext fun m => ?_
  rw [absDiff_step gen (v0.toBV 32) (v1.toBV 32)]
  simp only [air_sem]

/-- `basic.clampAdd`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem clampAdd_step (call : Oracle) (p0 : BitVec 16) (p1 : BitVec 16) (m : Zig.Mem) :
    (execFunc program call air_clampAdd [(Value.int false 16 p0), (Value.int false 16 p1)]).run m =
      (fun v => ((Value.int false 16 v), m)) <$> Basic.clampAdd p0 p1 := by
  conv => rhs; rw [Basic.clampAdd]
  simp (maxSteps := 2000000) only [air_clampAdd, air_sem, policy_clampAdd, entry_clampAdd, frame_clampAdd, source_1]

theorem clampAdd_fix (args : List Value)
    (h : argsOk air_clampAdd air_clampAdd.params.toList args = true) :
    execFunc program gen air_clampAdd args = gen "basic.clampAdd" args := by
  replace h : argsOk air_clampAdd [0, 0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain ⟨v1, args, rfl, h1, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOk (.int false 16) v0 = true := h0
  rw [valOk_int h0]
  replace h1 : valOk (.int false 16) v1 = true := h1
  rw [valOk_int h1]
  refine StateT.ext fun m => ?_
  rw [clampAdd_step gen (v0.toBV 16) (v1.toBV 16)]
  simp only [air_sem]

set_option maxHeartbeats 400000 in
/-- `basic.classify`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem classify_step (call : Oracle) (p0 : BitVec 8) (m : Zig.Mem) :
    (execFunc program call air_classify [(Value.int false 8 p0)]).run m =
      (fun v => ((Value.int false 8 v), m)) <$> Basic.classify p0 := by
  conv => rhs; rw [Basic.classify]
  simp (maxSteps := 2000000) only [air_classify, air_sem, policy_classify, entry_classify, frame_classify, source_2]

theorem classify_fix (args : List Value)
    (h : argsOk air_classify air_classify.params.toList args = true) :
    execFunc program gen air_classify args = gen "basic.classify" args := by
  replace h : argsOk air_classify [0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOk (.int false 8) v0 = true := h0
  rw [valOk_int h0]
  refine StateT.ext fun m => ?_
  rw [classify_step gen (v0.toBV 8)]
  simp only [air_sem]

/-- `basic.scale`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem scale_step (call : Oracle) (p0 : BitVec 32) (p1 : BitVec 8) (m : Zig.Mem) :
    (execFunc program call air_scale [(Value.int false 32 p0), (Value.int false 8 p1)]).run m =
      (fun v => ((Value.int false 32 v), m)) <$> Basic.scale p0 p1 := by
  conv => rhs; rw [Basic.scale]
  simp (maxSteps := 2000000) only [air_scale, air_sem, policy_scale, entry_scale, frame_scale, source_3]

theorem scale_fix (args : List Value)
    (h : argsOk air_scale air_scale.params.toList args = true) :
    execFunc program gen air_scale args = gen "basic.scale" args := by
  replace h : argsOk air_scale [0, 1] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain ⟨v1, args, rfl, h1, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOk (.int false 32) v0 = true := h0
  rw [valOk_int h0]
  replace h1 : valOk (.int false 8) v1 = true := h1
  rw [valOk_int h1]
  refine StateT.ext fun m => ?_
  rw [scale_step gen (v0.toBV 32) (v1.toBV 8)]
  simp only [air_sem]

set_option maxHeartbeats 400000 in
/-- `basic.tardiness`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem tardiness_step (call : Oracle) (p0 : BitVec 32) (p1 : BitVec 32) (m : Zig.Mem) :
    (execFunc program call air_tardiness [(Value.int false 32 p0), (Value.int false 32 p1)]).run m =
      (fun v => ((Value.int false 32 v), m)) <$> Basic.tardiness p0 p1 := by
  conv => rhs; rw [Basic.tardiness]
  simp (maxSteps := 2000000) only [air_tardiness, air_sem, policy_tardiness, entry_tardiness, frame_tardiness, source_5]

theorem tardiness_fix (args : List Value)
    (h : argsOk air_tardiness air_tardiness.params.toList args = true) :
    execFunc program gen air_tardiness args = gen "basic.tardiness" args := by
  replace h : argsOk air_tardiness [0, 0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain ⟨v1, args, rfl, h1, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOk (.int false 32) v0 = true := h0
  rw [valOk_int h0]
  replace h1 : valOk (.int false 32) v1 = true := h1
  rw [valOk_int h1]
  refine StateT.ext fun m => ?_
  rw [tardiness_step gen (v0.toBV 32) (v1.toBV 32)]
  simp only [air_sem]

set_option maxHeartbeats 400000 in
/-- `basic.weightedTardiness`: the AIR semantics of the decoded function, with the generated program answering its calls, equals the generated definition. -/
theorem weightedTardiness_step (p0 : struct_basic'Job) (p1 : BitVec 32) (m : Zig.Mem) :
    (execFunc program gen air_weightedTardiness [(struct_basic'Job.enc p0), (Value.int false 32 p1)]).run m =
      (fun v => ((Value.int false 32 v), m)) <$> Basic.weightedTardiness p0 p1 := by
  conv => rhs; rw [Basic.weightedTardiness]
  simp (maxSteps := 2000000) only [air_sem, policy_weightedTardiness, entry_weightedTardiness, frame_weightedTardiness, source_7, callee_0, bound_0]

theorem weightedTardiness_fix (args : List Value)
    (h : argsOk air_weightedTardiness air_weightedTardiness.params.toList args = true) :
    execFunc program gen air_weightedTardiness args = gen "basic.weightedTardiness" args := by
  replace h : argsOk air_weightedTardiness [0, 1] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain ⟨v1, args, rfl, h1, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOkIn air_weightedTardiness (air_weightedTardiness.types.size + 1) 0 v0 = true := h0
  rw [(air_weightedTardiness_typed0 5).inv _ h0]
  replace h1 : valOk (.int false 32) v1 = true := h1
  rw [valOk_int h1]
  refine StateT.ext fun m => ?_
  rw [weightedTardiness_step (struct_basic'Job.dec v0) (v1.toBV 32)]
  simp only [air_sem]

/-- The generated program satisfies every certified function's AIR equation. -/
theorem gen_fixpoint : Fixpoint program gen table :=
  ⟨(by intro f args hp ha; rw [lookup_absDiff] at hp; cases hp; exact absDiff_fix args ha), (by intro f args hp ha; rw [lookup_clampAdd] at hp; cases hp; exact clampAdd_fix args ha), (by intro f args hp ha; rw [lookup_classify] at hp; cases hp; exact classify_fix args ha), (by intro f args hp ha; rw [lookup_scale] at hp; cases hp; exact scale_fix args ha), (by intro f args hp ha; rw [lookup_tardiness] at hp; cases hp; exact tardiness_fix args ha), (by intro f args hp ha; rw [lookup_weightedTardiness] at hp; cases hp; exact weightedTardiness_fix args ha), trivial⟩

/-- The AIR semantics restricted to the certified names, using the complete original
program's lookup and cost policy, is below the
generated program: every terminating AIR behaviour is the generated definition's. -/
theorem run_le_gen : Lean.Order.PartialOrder.rel (runOn program table) gen :=
  run_le_of_table gen_fixpoint

/-- `basic.absDiff` makes no certified call: its AIR semantics equals the generated definition. -/
theorem absDiff_run (p0 : BitVec 32) (p1 : BitVec 32) (m : Zig.Mem) :
    (runOn program table "basic.absDiff" [(Value.int true 32 p0), (Value.int true 32 p1)]).run m =
      (fun v => ((Value.int false 32 v), m)) <$> Basic.absDiff p0 p1 := by
  rw [runOn_of_lookup (by decide) lookup_absDiff]
  exact absDiff_step _ p0 p1 m

theorem absDiff_complete (p0 : BitVec 32) (p1 : BitVec 32) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun v => ((Value.int false 32 v), m)) <$> Basic.absDiff p0 p1)
      ((runOn program table "basic.absDiff" [(Value.int true 32 p0), (Value.int true 32 p1)]).run m) :=
  rel_of_eq (absDiff_run p0 p1 m).symm

/-- `basic.clampAdd` makes no certified call: its AIR semantics equals the generated definition. -/
theorem clampAdd_run (p0 : BitVec 16) (p1 : BitVec 16) (m : Zig.Mem) :
    (runOn program table "basic.clampAdd" [(Value.int false 16 p0), (Value.int false 16 p1)]).run m =
      (fun v => ((Value.int false 16 v), m)) <$> Basic.clampAdd p0 p1 := by
  rw [runOn_of_lookup (by decide) lookup_clampAdd]
  exact clampAdd_step _ p0 p1 m

theorem clampAdd_complete (p0 : BitVec 16) (p1 : BitVec 16) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun v => ((Value.int false 16 v), m)) <$> Basic.clampAdd p0 p1)
      ((runOn program table "basic.clampAdd" [(Value.int false 16 p0), (Value.int false 16 p1)]).run m) :=
  rel_of_eq (clampAdd_run p0 p1 m).symm

/-- `basic.classify` makes no certified call: its AIR semantics equals the generated definition. -/
theorem classify_run (p0 : BitVec 8) (m : Zig.Mem) :
    (runOn program table "basic.classify" [(Value.int false 8 p0)]).run m =
      (fun v => ((Value.int false 8 v), m)) <$> Basic.classify p0 := by
  rw [runOn_of_lookup (by decide) lookup_classify]
  exact classify_step _ p0 m

theorem classify_complete (p0 : BitVec 8) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun v => ((Value.int false 8 v), m)) <$> Basic.classify p0)
      ((runOn program table "basic.classify" [(Value.int false 8 p0)]).run m) :=
  rel_of_eq (classify_run p0 m).symm

/-- `basic.scale` makes no certified call: its AIR semantics equals the generated definition. -/
theorem scale_run (p0 : BitVec 32) (p1 : BitVec 8) (m : Zig.Mem) :
    (runOn program table "basic.scale" [(Value.int false 32 p0), (Value.int false 8 p1)]).run m =
      (fun v => ((Value.int false 32 v), m)) <$> Basic.scale p0 p1 := by
  rw [runOn_of_lookup (by decide) lookup_scale]
  exact scale_step _ p0 p1 m

theorem scale_complete (p0 : BitVec 32) (p1 : BitVec 8) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun v => ((Value.int false 32 v), m)) <$> Basic.scale p0 p1)
      ((runOn program table "basic.scale" [(Value.int false 32 p0), (Value.int false 8 p1)]).run m) :=
  rel_of_eq (scale_run p0 p1 m).symm

/-- `basic.tardiness` makes no certified call: its AIR semantics equals the generated definition. -/
theorem tardiness_run (p0 : BitVec 32) (p1 : BitVec 32) (m : Zig.Mem) :
    (runOn program table "basic.tardiness" [(Value.int false 32 p0), (Value.int false 32 p1)]).run m =
      (fun v => ((Value.int false 32 v), m)) <$> Basic.tardiness p0 p1 := by
  rw [runOn_of_lookup (by decide) lookup_tardiness]
  exact tardiness_step _ p0 p1 m

theorem tardiness_complete (p0 : BitVec 32) (p1 : BitVec 32) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun v => ((Value.int false 32 v), m)) <$> Basic.tardiness p0 p1)
      ((runOn program table "basic.tardiness" [(Value.int false 32 p0), (Value.int false 32 p1)]).run m) :=
  rel_of_eq (tardiness_run p0 p1 m).symm

/-- `basic.weightedTardiness`: every terminating AIR run is the generated definition's. -/
theorem weightedTardiness_sound (p0 : struct_basic'Job) (p1 : BitVec 32) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((runOn program table "basic.weightedTardiness" [(struct_basic'Job.enc p0), (Value.int false 32 p1)]).run m)
      ((fun v => ((Value.int false 32 v), m)) <$> Basic.weightedTardiness p0 p1) := by
  have h : Lean.Order.PartialOrder.rel ((runOn program table "basic.weightedTardiness" [(struct_basic'Job.enc p0), (Value.int false 32 p1)]).run m)
      ((gen "basic.weightedTardiness" [(struct_basic'Job.enc p0), (Value.int false 32 p1)]).run m) := run_le_gen "basic.weightedTardiness" [(struct_basic'Job.enc p0), (Value.int false 32 p1)] m
  simp only [air_sem] at h
  exact h

/-- `basic.weightedTardiness`: the generated definition terminates only as the AIR does: it is below `run`. -/
theorem weightedTardiness_complete (p0 : struct_basic'Job) (p1 : BitVec 32) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun v => ((Value.int false 32 v), m)) <$> Basic.weightedTardiness p0 p1)
      ((runOn program table "basic.weightedTardiness" [(struct_basic'Job.enc p0), (Value.int false 32 p1)]).run m) := by
  have h_complete : (fun g => ∀ (a0 : Job) (a1 : BitVec 32) (m : Zig.Mem), True → Lean.Order.PartialOrder.rel ((fun v => ((Value.int false 32 v), m)) <$> g a0 a1) ((runOn program table "basic.weightedTardiness" [(struct_basic'Job.enc a0), (Value.int false 32 a1)]).run m)) ((fun (v0 : Job) (v1 : BitVec 32) => Basic.weightedTardiness v0 v1)) := by
    intro a0 a1 m hfixed
    conv => lhs; delta Basic.weightedTardiness
    rw [runOn_of_lookup (by decide) lookup_weightedTardiness]
    simp (config := { failIfUnchanged := false }) only [air_sem, id_map', policy_weightedTardiness, entry_weightedTardiness, frame_weightedTardiness, source_7, callee_0, bound_0, Env.val, Frame.cell]
    all_goals repeat (first
      | with_reducible exact Lean.Order.PartialOrder.rel_refl
      | exact tardiness_complete _ _ _
      | (refine Lean.Order.PartialOrder.rel_trans ?_ (Lean.Order.MonoBind.bind_mono_left (tardiness_complete _ _ _))
         simp only [bind_map_left]
         first
         | refine bind_le_ok _ (fun _ => True) (fun _ _ => True.intro) ?_
         | (conv => lhs; rw [← bind_pure_comp]
            refine bind_le_ok _ (fun _ => True) (fun _ _ => True.intro) ?_)
         rintro r _
         simp (config := { failIfUnchanged := false }) only [air_sem, id_map', policy_weightedTardiness, entry_weightedTardiness, frame_weightedTardiness, source_7, callee_0, bound_0, Env.val, Frame.cell])
      | (with_reducible refine map_bind_le_ok _ _ Lean.Order.PartialOrder.rel_refl (fun _ => True) (fun _ _ => True.intro) ?_
         intro r _; simp (config := { failIfUnchanged := false }) only [air_sem, id_map', policy_weightedTardiness, entry_weightedTardiness, frame_weightedTardiness, source_7, callee_0, bound_0, Env.val, Frame.cell])
      | (split <;> simp (config := { failIfUnchanged := false }) only [air_sem, id_map', policy_weightedTardiness, entry_weightedTardiness, frame_weightedTardiness, source_7, callee_0, bound_0, Env.val, Frame.cell, *])
      | (with_reducible apply Lean.Order.MonoBind.bind_mono_right; intro)
      | (simp only [map_bind]; with_reducible apply Lean.Order.MonoBind.bind_mono_right; intro)
      | exact Lean.Order.PartialOrder.rel_refl
      | (apply Lean.Order.MonoBind.bind_mono_right; intro))
  exact h_complete p0 p1 m (by simp)

/-- `basic.weightedTardiness`: its AIR semantics equals the generated definition. -/
theorem weightedTardiness_eq (p0 : struct_basic'Job) (p1 : BitVec 32) (m : Zig.Mem) :
    (runOn program table "basic.weightedTardiness" [(struct_basic'Job.enc p0), (Value.int false 32 p1)]).run m =
      (fun v => ((Value.int false 32 v), m)) <$> Basic.weightedTardiness p0 p1 :=
  Lean.Order.PartialOrder.rel_antisymm (weightedTardiness_sound p0 p1 m) (weightedTardiness_complete p0 p1 m)

def typed_weightedTardiness (args : List Value) : Bool := argsOk air_weightedTardiness air_weightedTardiness.params.toList args
theorem typed_weightedTardiness_ok (w0 : Value) (h0 : (struct_basic'Job.enc (struct_basic'Job.dec w0)) = w0) (p1 : BitVec 32) : typed_weightedTardiness [w0, (Value.int false 32 p1)] = true := by
  simp only [typed_weightedTardiness, ↓h0, air_sem]

def typed_totalWeightedTardiness (args : List Value) : Bool := argsOk air_totalWeightedTardiness air_totalWeightedTardiness.params.toList args
theorem typed_totalWeightedTardiness_ok (p0 : Zig.Slice) : typed_totalWeightedTardiness [(Value.slice p0)] = true := by
  simp only [typed_totalWeightedTardiness, air_sem]

/-- The caller of a function read each of its slices (`Zig.readSlice`) from `m₀`. -/
def viewReady (m₀ : Zig.Mem) : String → List Value → Prop
  | "basic.weightedTardiness", _ => True
  | "basic.totalWeightedTardiness", args =>
    (∀ s, args[0]? = some (Value.slice s) → ∃ a, readAt m₀ (Zig.readSlice (struct_basic'Job) 4 s) = pure a)
  | _, _ => True

/-- The generated definitions as the answers to a view's calls, from the memory `m₀` of the
outermost call: each gets the items that `Zig.readSlice` reads there (`readAt`). -/
def viewGen (m₀ : Zig.Mem) : Oracle
  | "basic.weightedTardiness", args =>
    if typed_weightedTardiness args then StateT.lift (do
      (fun v => (Value.int false 32 v)) <$> Basic.weightedTardiness (struct_basic'Job.dec (args.getD 0 .void)) ((args.getD 1 .void).toBV 32))
    else StateT.lift stuck
  | "basic.totalWeightedTardiness", args =>
    if typed_totalWeightedTardiness args then StateT.lift (do
      let a0 ← readAt m₀ (Zig.readSlice (struct_basic'Job) 4 ((args.getD 0 .void).toSlice))
      (fun v => (Value.int false 64 v)) <$> Basic.totalWeightedTardiness a0)
    else StateT.lift stuck
  | _, _ => StateT.lift stuck

theorem viewGen_weightedTardiness (m₀ : Zig.Mem) (p0 : struct_basic'Job) (p1 : BitVec 32) (m : Zig.Mem) :
    (viewGen m₀ "basic.weightedTardiness" [(struct_basic'Job.enc p0), (Value.int false 32 p1)]).run m = (fun v => ((Value.int false 32 v), m)) <$> Basic.weightedTardiness p0 p1 := by
  simp only [viewGen, typed_weightedTardiness_ok, air_sem]

theorem viewGen_totalWeightedTardiness (m₀ : Zig.Mem) (p0 : Zig.Slice) (a0 : Array (struct_basic'Job)) (r0 : readAt m₀ (Zig.readSlice (struct_basic'Job) 4 p0) = pure a0) (m : Zig.Mem) :
    (viewGen m₀ "basic.totalWeightedTardiness" [Value.slice p0]).run m = (fun v => ((Value.int false 64 v), m)) <$> Basic.totalWeightedTardiness a0 := by
  simp only [viewGen, typed_totalWeightedTardiness_ok, r0, air_sem]

/-- The certified functions of `table` call only each other. -/
theorem closed : (table.all fun n => (program.lookup n).all fun f =>
    Walk.everyBody (callsIn (program.fnTargets f) table) f.body.toList) = true := by
  simp only [table, List.all_cons, List.all_nil, Option.all_some, Walk.everyBody, Walk.everyInst, Walk.everyCases, callsIn, air_sem, lookup_absDiff, air_absDiff, source_0, lookup_clampAdd, air_clampAdd, source_1, lookup_classify, air_classify, source_2, lookup_scale, air_scale, source_3, lookup_tardiness, air_tardiness, source_5, lookup_weightedTardiness, source_7, callee_0, bound_0]

theorem weightedTardiness_answer : ∀ (m₀ : Zig.Mem) (args : List Value) (m : Zig.Mem), m₀.ClockWf →
      viewReady m₀ "basic.weightedTardiness" args → UpToReads m₀ m →
      RelLe false (fun p q => p.1 = q.1 ∧ p.1.noPtr = true ∧ UpToReads m₀ p.2 ∧ q.2 = m₀)
        ((run program "basic.weightedTardiness" args).run m) ((viewGen m₀ "basic.weightedTardiness" args).run m₀) := by
  intro m₀ args m _
  by_cases h : typed_weightedTardiness args = true
  ·
    replace h : argsOk air_weightedTardiness [0, 1] args = true := h
    obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
    obtain ⟨v1, args, rfl, h1, h⟩ := argsOk_cons h
    obtain rfl := argsOk_nil h
    replace h0 : valOkIn air_weightedTardiness (air_weightedTardiness.types.size + 1) 0 v0 = true := h0
    rw [(air_weightedTardiness_typed0 5).inv _ h0]
    replace h1 : valOk (.int false 32) v1 = true := h1
    rw [valOk_int h1]
    intro _ hm
    generalize (struct_basic'Job.dec v0) = p0
    generalize (v1.toBV 32) = p1
    rw [viewGen_weightedTardiness m₀ p0 p1, ← runOn_eq_run closed (by decide)]
    exact relLe_answer _ (.of_eq (weightedTardiness_eq p0 p1 m)) (by intro v; first | rfl | (cases v <;> rfl)) hm
  · intro _ _
    simp only [viewGen, h, Bool.false_eq_true, ite_false]
    rw [run_of_lookup lookup_weightedTardiness, execFunc]
    split
    · exact absurd ‹_› h
    · exact .inr relR_stuck

/-- The items of `basic.sum`'s slice parameters, by their `arg` instruction. -/
def view_sum (a0 : Array (BitVec 32)) : InstId → Option (Array Value) :=
  fun k => if k = 0 then some (a0.map (fun x => (Value.int false 32 x))) else none

/-- The item type of each viewed slice. -/
def viewTy_sum : InstId → TyId :=
  fun k => if k = 0 then 8 else 0


/-- The generated exits of `basic.sum` as AIR exits. -/
def enc_sum : Basic.sumExit → Exit
  | .ret v => .ret (Value.int false 64 v)
  | .br9 => .br 9 .void
  | .br6 => .br 6 .void
  | .rep7 => .rep 7

set_option maxHeartbeats 600000 in
theorem sum_loop7_body (call : Oracle) (a0 : Array (BitVec 32)) (p0 : Zig.Slice) (hs0 : a0.size = p0.len.toNat) (args : List Value) (slots : List (InstId × Zig.Ptr)) (env : Env) (st : Frame) (x5 : BitVec 64)
    (h0 : env 0 = some (0, (Value.slice p0))) (h5 : env 5 = some (5, (Value.int false 64 x5))) (h1 : env 1 = some (3, .cell 1 3 [])) (h3 : env 3 = some (4, .cell 3 4 [])) (s : Basic.sumLocals) (m : Zig.Mem) :
    ((execIteration ⟨program, air_sum, args, call, (view_sum a0), slots⟩ (Array.toList #[⟨8, 5, (.load (.inst 3))⟩,
    ⟨9, 2, (.block #[⟨10, 1, (.bitcast false (.inst 8))⟩,
    ⟨11, 1, (.bitcast false (.inst 5))⟩,
    ⟨12, 7, (.cmp .lt (.inst 10) (.inst 11))⟩,
    ⟨13, 6, (.condBr (.inst 12) #[⟨14, 8, (.sliceElemVal (.inst 0) (.inst 8))⟩,
    ⟨29, 2, (.dbg (some "x") (some (.inst 14)))⟩,
    ⟨30, 2, (.line 3)⟩,
    ⟨15, 1, (.load (.inst 1))⟩,
    ⟨16, 1, (.intCast false (.inst 14))⟩,
    ⟨31, 2, (.line 3)⟩,
    ⟨17, 1, (.arith .add .checked (.inst 15) (.inst 16))⟩,
    ⟨18, 2, (.store (.inst 1) (.inst 17))⟩,
    ⟨32, 2, (.line 3)⟩,
    ⟨33, 2, (.dbg none none)⟩,
    ⟨19, 6, (.br 9 .void)⟩] #[⟨20, 6, (.br 6 .void)⟩])⟩])⟩,
    ⟨21, 5, (.arith .add .unchecked (.inst 8) (.int 5 (1 : Int)))⟩,
    ⟨22, 2, (.store (.inst 3) (.inst 21))⟩,
    ⟨23, 6, (.repeat 7)⟩]) env).run (Frame.setCell (Frame.setCell st 1 (some (Value.int false 64 s.total))) 3 (some (Value.int false 64 s.local3)))).run m =
      (fun r => ((enc_sum r.1, (Frame.setCell (Frame.setCell st 1 (some (Value.int false 64 r.2.total))) 3 (some (Value.int false 64 r.2.local3)))), m)) <$> (Basic.sum.loop7 a0 x5).run s := by
  conv => rhs; rw [Basic.sum.loop7]
  simp (maxSteps := 2000000) only [air_sum_name, air_sum_dialect, air_sum_body, air_sum_types, air_sum_layouts, air_sum_params, air_sum_abiCalls, air_sum_ioModel, air_sem, enc_sum, policy_sum, entry_sum, frame_sum, source_4, execFuncV, view_sum, len_of_size hs0, hs0, h0, h5, h1, h3, Env.val, Frame.cell]
  all_goals repeat (first
    | with_reducible rfl
    | (refine bind_congr fun _ => ?_)
    | (refine ite_congr rfl (fun _ => ?_) fun _ => ?_)
    | rfl)

theorem sum_loop7_comm (call : Oracle) (a0 : Array (BitVec 32)) (p0 : Zig.Slice) (hs0 : a0.size = p0.len.toNat) (args : List Value) (slots : List (InstId × Zig.Ptr)) (env : Env) (st : Frame) (x5 : BitVec 64)
    (h0 : env 0 = some (0, (Value.slice p0))) (h5 : env 5 = some (5, (Value.int false 64 x5))) (h1 : env 1 = some (3, .cell 1 3 [])) (h3 : env 3 = some (4, .cell 3 4 [])) (s : Basic.sumLocals) (m : Zig.Mem) :
    ((execLoop ⟨program, air_sum, args, call, (view_sum a0), slots⟩ 7 #[⟨8, 5, (.load (.inst 3))⟩,
    ⟨9, 2, (.block #[⟨10, 1, (.bitcast false (.inst 8))⟩,
    ⟨11, 1, (.bitcast false (.inst 5))⟩,
    ⟨12, 7, (.cmp .lt (.inst 10) (.inst 11))⟩,
    ⟨13, 6, (.condBr (.inst 12) #[⟨14, 8, (.sliceElemVal (.inst 0) (.inst 8))⟩,
    ⟨29, 2, (.dbg (some "x") (some (.inst 14)))⟩,
    ⟨30, 2, (.line 3)⟩,
    ⟨15, 1, (.load (.inst 1))⟩,
    ⟨16, 1, (.intCast false (.inst 14))⟩,
    ⟨31, 2, (.line 3)⟩,
    ⟨17, 1, (.arith .add .checked (.inst 15) (.inst 16))⟩,
    ⟨18, 2, (.store (.inst 1) (.inst 17))⟩,
    ⟨32, 2, (.line 3)⟩,
    ⟨33, 2, (.dbg none none)⟩,
    ⟨19, 6, (.br 9 .void)⟩] #[⟨20, 6, (.br 6 .void)⟩])⟩])⟩,
    ⟨21, 5, (.arith .add .unchecked (.inst 8) (.int 5 (1 : Int)))⟩,
    ⟨22, 2, (.store (.inst 3) (.inst 21))⟩,
    ⟨23, 6, (.repeat 7)⟩] env).run (Frame.setCell (Frame.setCell st 1 (some (Value.int false 64 s.total))) 3 (some (Value.int false 64 s.local3)))).run m =
      (fun r => (mapRes enc_sum (fun s : Basic.sumLocals => (Frame.setCell (Frame.setCell st 1 (some (Value.int false 64 s.total))) 3 (some (Value.int false 64 s.local3)))) r, m)) <$> (Zig.loop (Basic.sum.loop7 a0 x5) Basic.sum.again7).run s := by
  unfold execLoop
  exact loop_comm_pure _ _ (Exit.again 7) Basic.sum.again7 enc_sum (fun s : Basic.sumLocals => (Frame.setCell (Frame.setCell st 1 (some (Value.int false 64 s.total))) 3 (some (Value.int false 64 s.local3))))
    (fun s m => sum_loop7_body call a0 p0 hs0 args slots env st x5 h0 h5 h1 h3 s m)
    (by intro e; cases e <;> rfl) s m

theorem sum_loop7_exits (a0 : Array (BitVec 32)) (p0 : Zig.Slice) (hs0 : a0.size = p0.len.toNat) (x5 : BitVec 64) (s : Basic.sumLocals) (r : Basic.sumExit × Basic.sumLocals)
    (hr : ((Zig.loop (Basic.sum.loop7 a0 x5) Basic.sum.again7).run s).run = some (.ok r)) :
    Exit.again 7 (enc_sum r.1) = false ∧ exitOk [6] [] (enc_sum r.1) = true := by
  let env : Env := (Env.set (Env.set (Env.set (Env.set (fun _ => none) 0 0 (Value.slice p0)) 5 5 (Value.int false 64 x5)) 1 3 (.cell 1 3 [])) 3 4 (.cell 3 4 []))
  exact ok_transfer_pure (F := fun s : Basic.sumLocals => (Frame.setCell (Frame.setCell ({} : Frame) 1 (some (Value.int false 64 s.total))) 3 (some (Value.int false 64 s.local3))))
    (fun m => sum_loop7_comm (fun _ _ => StateT.lift stuck) a0 p0 hs0 [] [] env {} x5 (by simp [env, Env.set]) (by simp [env, Env.set]) (by simp [env, Env.set]) (by simp [env, Env.set]) s m)
    (execLoop_ok _ 7 _ env [6] [] (by simp [wfBody, wfInst, wfCases])) r hr

theorem sum_loop7 (call : Oracle) (a0 : Array (BitVec 32)) (args : List Value) (slots : List (InstId × Zig.Ptr)) (env : Env) (st : Frame) (B : Array Inst)
    (hB : B = #[⟨8, 5, (.load (.inst 3))⟩,
    ⟨9, 2, (.block #[⟨10, 1, (.bitcast false (.inst 8))⟩,
    ⟨11, 1, (.bitcast false (.inst 5))⟩,
    ⟨12, 7, (.cmp .lt (.inst 10) (.inst 11))⟩,
    ⟨13, 6, (.condBr (.inst 12) #[⟨14, 8, (.sliceElemVal (.inst 0) (.inst 8))⟩,
    ⟨29, 2, (.dbg (some "x") (some (.inst 14)))⟩,
    ⟨30, 2, (.line 3)⟩,
    ⟨15, 1, (.load (.inst 1))⟩,
    ⟨16, 1, (.intCast false (.inst 14))⟩,
    ⟨31, 2, (.line 3)⟩,
    ⟨17, 1, (.arith .add .checked (.inst 15) (.inst 16))⟩,
    ⟨18, 2, (.store (.inst 1) (.inst 17))⟩,
    ⟨32, 2, (.line 3)⟩,
    ⟨33, 2, (.dbg none none)⟩,
    ⟨19, 6, (.br 9 .void)⟩] #[⟨20, 6, (.br 6 .void)⟩])⟩])⟩,
    ⟨21, 5, (.arith .add .unchecked (.inst 8) (.int 5 (1 : Int)))⟩,
    ⟨22, 2, (.store (.inst 3) (.inst 21))⟩,
    ⟨23, 6, (.repeat 7)⟩])
    (h0 : env 0 = some (0, Value.slice (Value.toSlice (env.val 0)))) (h5 : env 5 = some (5, (Value.int false 64 (Value.toBV 64 (env.val 5))))) (h1 : env 1 = some (3, .cell 1 3 [])) (h3 : env 3 = some (4, .cell 3 4 [])) (hs0 : a0.size = (Value.toSlice (env.val 0)).len.toNat)
    (hc1 : st.cells 1 = some (Value.int false 64 (Value.toBV 64 (st.cell 1)))) (hc3 : st.cells 3 = some (Value.int false 64 (Value.toBV 64 (st.cell 3)))) :
    (execLoop ⟨program, air_sum, args, call, (view_sum a0), slots⟩ 7 B env).run st =
      StateT.lift (mapRes enc_sum (fun s : Basic.sumLocals => (Frame.setCell (Frame.setCell st 1 (some (Value.int false 64 s.total))) 3 (some (Value.int false 64 s.local3)))) <$>
        (Zig.loop (Basic.sum.loop7 a0 (Value.toBV 64 (env.val 5))) Basic.sum.again7).run { (default : Basic.sumLocals) with total := (Value.toBV 64 (st.cell 1)), local3 := (Value.toBV 64 (st.cell 3)) }) := by
  subst hB
  have e : (Frame.setCell (Frame.setCell st 1 (some (Value.int false 64 { (default : Basic.sumLocals) with total := (Value.toBV 64 (st.cell 1)), local3 := (Value.toBV 64 (st.cell 3)) }.total))) 3 (some (Value.int false 64 { (default : Basic.sumLocals) with total := (Value.toBV 64 (st.cell 1)), local3 := (Value.toBV 64 (st.cell 3)) }.local3))) = st := by
    dsimp only
    rw [Frame.setCell_eq _ _ _ hc1, Frame.setCell_eq _ _ _ hc3]
  conv => lhs; rw [← e]
  apply StateT.ext; intro m
  rw [lift_map_run]
  exact sum_loop7_comm call a0 (Value.toSlice (env.val 0)) hs0 args slots env st (Value.toBV 64 (env.val 5)) h0 h5 h1 h3 { (default : Basic.sumLocals) with total := (Value.toBV 64 (st.cell 1)), local3 := (Value.toBV 64 (st.cell 3)) } m

/-- `basic.sum` run with the items of its slices as a view equals the generated definition. -/
theorem sum_view (call : Oracle) (p0 : Zig.Slice) (a0 : Array (BitVec 32)) (hs0 : a0.size = p0.len.toNat) (m : Zig.Mem) :
    (execFuncV program call (view_sum a0) air_sum [Value.slice p0]).run m =
      (fun v => ((Value.int false 64 v), m)) <$> Basic.sum a0 := by
  conv => rhs; rw [Basic.sum]
  simp (maxSteps := 2000000) only [air_sum_name, air_sum_dialect, air_sum_body, air_sum_types, air_sum_layouts, air_sum_params, air_sum_abiCalls, air_sum_ioModel, air_sem, enc_sum, policy_sum, entry_sum, frame_sum, source_4, execFuncV, view_sum, len_of_size hs0, hs0, sum_loop7, Env.val, Frame.cell]
  all_goals repeat (first
    | with_reducible rfl
    | (refine bind_congr_ok _ _ (fun r hr => sum_loop7_exits a0 p0 hs0 _ _ r hr) ?_
       rintro ⟨e, s⟩ ⟨ha, hk⟩
       cases e <;> simp (config := { failIfUnchanged := false }) (maxSteps := 2000000) only [air_sum_name, air_sum_dialect, air_sum_body, air_sum_types, air_sum_layouts, air_sum_params, air_sum_abiCalls, air_sum_ioModel, air_sem, enc_sum, policy_sum, entry_sum, frame_sum, source_4, execFuncV, view_sum, len_of_size hs0, hs0, sum_loop7, Env.val, Frame.cell, Exit.again, exitOk] at ha hk ⊢)
    | (refine bind_congr fun _ => ?_)
    | (refine ite_congr rfl (fun _ => ?_) fun _ => ?_)
    | rfl)

/-- `basic.sum`, called with the items its caller read (`Zig.readSlice`, from `m`): the AIR
semantics has the generated definition's values and errors, and its memory is `m` up to read
entries of the running thread (`UpToReads`). -/
theorem sum_step (call : Oracle) (p0 : Zig.Slice) (m : Zig.Mem) (hwf : m.ClockWf)
    (a0 : Array (BitVec 32)) (m0 : Zig.Mem)
    (r0 : ((Zig.readSlice (BitVec 32) 4 p0).run m).run = some (.ok (a0, m0))) :
    RelR (fun p q => p.1 = q.1 ∧ UpToReads m p.2 ∧ q.2 = m)
      ((execFunc program call air_sum [Value.slice p0]).run m)
      ((fun v => ((Value.int false 64 v), m)) <$> Basic.sum a0) := by
  obtain ⟨v0, hs0, -⟩ := holds_of_readSlice (f := air_sum) (t := 8) (a := 4)
    (fun x => (Value.int false 32 x)) r0 hwf (fun q al => by simp only [air_sem, source_4])
    (fun size al h => by
      simp only [air_sem, source_4, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      decide)
  rw [← sum_view call p0 a0 hs0 m]
  refine execFunc_view program m air_sum _ call (view_sum a0) viewTy_sum
    (by simp only [roBody, Walk.everyBody, Walk.everyInst, Walk.everyCases, roInst, ViewCall.fits, argAt, air_sem, source_4, view_sum, viewTy_sum,
      List.find?_cons, List.find?_nil, cond_true, cond_false, Option.isSome_some])
    ⟨by simp [Value.noPtr], ?_⟩ policy_sum (GlobalsRo.of_noBlocks (by decide) m)
  intro k items idx t hk ha
  simp only [view_sum] at hk
  split at hk
  · cases hk
    subst_vars
    rw [show argAt air_sum 0 = some (0, 0) from rfl] at ha
    cases ha
    exact ⟨p0, 4, rfl, rfl, v0, by simp [Value.noPtr]⟩
  all_goals cases hk

/-- The items of `basic.totalWeightedTardiness`'s slice parameters, by their `arg` instruction. -/
def view_totalWeightedTardiness (a0 : Array (struct_basic'Job)) : InstId → Option (Array Value) :=
  fun k => if k = 0 then some (a0.map (fun x => (struct_basic'Job.enc x))) else none

/-- The item type of each viewed slice. -/
def viewTy_totalWeightedTardiness : InstId → TyId :=
  fun k => if k = 0 then 11 else 0


/-- The generated exits of `basic.totalWeightedTardiness` as AIR exits. -/
def enc_totalWeightedTardiness : Basic.totalWeightedTardinessExit → Exit
  | .ret v => .ret (Value.int false 64 v)
  | .br20 => .br 20 .void
  | .br35 => .br 35 .void
  | .br9 => .br 9 .void
  | .br7 => .br 7 .void
  | .rep8 => .rep 8

set_option maxHeartbeats 1400000 in
theorem totalWeightedTardiness_loop8_body (m₀ : Zig.Mem) (a0 : Array (struct_basic'Job)) (p0 : Zig.Slice) (hs0 : a0.size = p0.len.toNat) (r0 : readAt m₀ (Zig.readSlice (struct_basic'Job) 4 p0) = pure a0) (args : List Value) (slots : List (InstId × Zig.Ptr)) (env : Env) (st : Frame) 
    (h0 : env 0 = some (0, (Value.slice p0))) (h1 : env 1 = some (3, .cell 1 3 [])) (h3 : env 3 = some (5, .cell 3 5 [])) (h5 : env 5 = some (6, .cell 5 6 [])) (s : Basic.totalWeightedTardinessLocals) (m : Zig.Mem) :
    ((execIteration ⟨program, air_totalWeightedTardiness, args, (viewGen m₀), (view_totalWeightedTardiness a0), slots⟩ (Array.toList #[⟨9, 2, (.block #[⟨58, 2, (.line 5)⟩,
    ⟨10, 7, (.load (.inst 5))⟩,
    ⟨59, 2, (.line 5)⟩,
    ⟨11, 7, (.sliceLen (.inst 0))⟩,
    ⟨12, 1, (.bitcast false (.inst 10))⟩,
    ⟨13, 1, (.bitcast false (.inst 11))⟩,
    ⟨14, 9, (.cmp .lt (.inst 12) (.inst 13))⟩,
    ⟨15, 8, (.condBr (.inst 14) #[⟨60, 2, (.line 6)⟩,
    ⟨16, 1, (.load (.inst 3))⟩,
    ⟨61, 2, (.line 6)⟩,
    ⟨17, 7, (.load (.inst 5))⟩,
    ⟨62, 2, (.line 6)⟩,
    ⟨18, 7, (.sliceLen (.inst 0))⟩,
    ⟨19, 9, (.cmp .lt (.inst 17) (.inst 18))⟩,
    ⟨20, 2, (.block #[⟨21, 8, (.condBr (.inst 19) #[⟨22, 8, (.br 20 .void)⟩] #[⟨23, 8, (.call (.func "debug.FullPanic((function 'defaultPanic')).outOfBounds" true none) #[(.inst 17), (.inst 18)])⟩,
    ⟨24, 8, .unreach⟩])⟩])⟩,
    ⟨25, 11, (.sliceElemVal (.inst 0) (.inst 17))⟩,
    ⟨26, 4, (.load (.inst 1))⟩,
    ⟨63, 2, (.line 6)⟩,
    ⟨27, 4, (.call (.func "basic.weightedTardiness" false none) #[(.inst 25), (.inst 26)])⟩,
    ⟨28, 1, (.intCast false (.inst 27))⟩,
    ⟨64, 2, (.line 6)⟩,
    ⟨29, 1, (.arith .add .checked (.inst 16) (.inst 28))⟩,
    ⟨30, 2, (.store (.inst 3) (.inst 29))⟩,
    ⟨65, 2, (.line 7)⟩,
    ⟨31, 4, (.load (.inst 1))⟩,
    ⟨32, 7, (.load (.inst 5))⟩,
    ⟨66, 2, (.line 7)⟩,
    ⟨33, 7, (.sliceLen (.inst 0))⟩,
    ⟨34, 9, (.cmp .lt (.inst 32) (.inst 33))⟩,
    ⟨35, 2, (.block #[⟨36, 8, (.condBr (.inst 34) #[⟨37, 8, (.br 35 .void)⟩] #[⟨38, 8, (.call (.func "debug.FullPanic((function 'defaultPanic')).outOfBounds" true none) #[(.inst 32), (.inst 33)])⟩,
    ⟨39, 8, .unreach⟩])⟩])⟩,
    ⟨40, 11, (.sliceElemVal (.inst 0) (.inst 32))⟩,
    ⟨67, 2, (.line 7)⟩,
    ⟨41, 4, (.structFieldVal (.inst 40) 0)⟩,
    ⟨68, 2, (.line 7)⟩,
    ⟨42, 4, (.arith .add .checked (.inst 31) (.inst 41))⟩,
    ⟨43, 2, (.store (.inst 1) (.inst 42))⟩,
    ⟨69, 2, (.line 8)⟩,
    ⟨70, 2, (.dbg none none)⟩,
    ⟨71, 2, (.line 5)⟩,
    ⟨44, 7, (.load (.inst 5))⟩,
    ⟨72, 2, (.line 5)⟩,
    ⟨45, 7, (.arith .add .checked (.inst 44) (.int 7 (1 : Int)))⟩,
    ⟨46, 2, (.store (.inst 5) (.inst 45))⟩,
    ⟨47, 8, (.br 9 .void)⟩] #[⟨48, 8, (.br 7 .void)⟩])⟩])⟩,
    ⟨49, 8, (.repeat 8)⟩]) env).run (Frame.setCell (Frame.setCell (Frame.setCell st 1 (some (Value.int false 32 s.t))) 3 (some (Value.int false 64 s.cost))) 5 (some (Value.int false 64 s.i)))).run m =
      (fun r => ((enc_totalWeightedTardiness r.1, (Frame.setCell (Frame.setCell (Frame.setCell st 1 (some (Value.int false 32 r.2.t))) 3 (some (Value.int false 64 r.2.cost))) 5 (some (Value.int false 64 r.2.i)))), m)) <$> (Basic.totalWeightedTardiness.loop8 a0).run s := by
  conv => rhs; rw [Basic.totalWeightedTardiness.loop8]
  simp (maxSteps := 2000000) only [air_totalWeightedTardiness_name, air_totalWeightedTardiness_dialect, air_totalWeightedTardiness_body, air_totalWeightedTardiness_types, air_totalWeightedTardiness_layouts, air_totalWeightedTardiness_params, air_totalWeightedTardiness_abiCalls, air_totalWeightedTardiness_ioModel, air_sem, enc_totalWeightedTardiness, policy_totalWeightedTardiness, entry_totalWeightedTardiness, frame_totalWeightedTardiness, source_6, callee_1, callee_2, bound_2, viewGen, typed_weightedTardiness_ok, execFuncV, view_totalWeightedTardiness, len_of_size hs0, hs0, r0, h0, h1, h3, h5, Env.val, Frame.cell]
  all_goals repeat (first
    | with_reducible rfl
    | (refine bind_congr fun _ => ?_)
    | (refine ite_congr rfl (fun _ => ?_) fun _ => ?_)
    | rfl)

theorem totalWeightedTardiness_loop8_comm (m₀ : Zig.Mem) (a0 : Array (struct_basic'Job)) (p0 : Zig.Slice) (hs0 : a0.size = p0.len.toNat) (r0 : readAt m₀ (Zig.readSlice (struct_basic'Job) 4 p0) = pure a0) (args : List Value) (slots : List (InstId × Zig.Ptr)) (env : Env) (st : Frame) 
    (h0 : env 0 = some (0, (Value.slice p0))) (h1 : env 1 = some (3, .cell 1 3 [])) (h3 : env 3 = some (5, .cell 3 5 [])) (h5 : env 5 = some (6, .cell 5 6 [])) (s : Basic.totalWeightedTardinessLocals) (m : Zig.Mem) :
    ((execLoop ⟨program, air_totalWeightedTardiness, args, (viewGen m₀), (view_totalWeightedTardiness a0), slots⟩ 8 #[⟨9, 2, (.block #[⟨58, 2, (.line 5)⟩,
    ⟨10, 7, (.load (.inst 5))⟩,
    ⟨59, 2, (.line 5)⟩,
    ⟨11, 7, (.sliceLen (.inst 0))⟩,
    ⟨12, 1, (.bitcast false (.inst 10))⟩,
    ⟨13, 1, (.bitcast false (.inst 11))⟩,
    ⟨14, 9, (.cmp .lt (.inst 12) (.inst 13))⟩,
    ⟨15, 8, (.condBr (.inst 14) #[⟨60, 2, (.line 6)⟩,
    ⟨16, 1, (.load (.inst 3))⟩,
    ⟨61, 2, (.line 6)⟩,
    ⟨17, 7, (.load (.inst 5))⟩,
    ⟨62, 2, (.line 6)⟩,
    ⟨18, 7, (.sliceLen (.inst 0))⟩,
    ⟨19, 9, (.cmp .lt (.inst 17) (.inst 18))⟩,
    ⟨20, 2, (.block #[⟨21, 8, (.condBr (.inst 19) #[⟨22, 8, (.br 20 .void)⟩] #[⟨23, 8, (.call (.func "debug.FullPanic((function 'defaultPanic')).outOfBounds" true none) #[(.inst 17), (.inst 18)])⟩,
    ⟨24, 8, .unreach⟩])⟩])⟩,
    ⟨25, 11, (.sliceElemVal (.inst 0) (.inst 17))⟩,
    ⟨26, 4, (.load (.inst 1))⟩,
    ⟨63, 2, (.line 6)⟩,
    ⟨27, 4, (.call (.func "basic.weightedTardiness" false none) #[(.inst 25), (.inst 26)])⟩,
    ⟨28, 1, (.intCast false (.inst 27))⟩,
    ⟨64, 2, (.line 6)⟩,
    ⟨29, 1, (.arith .add .checked (.inst 16) (.inst 28))⟩,
    ⟨30, 2, (.store (.inst 3) (.inst 29))⟩,
    ⟨65, 2, (.line 7)⟩,
    ⟨31, 4, (.load (.inst 1))⟩,
    ⟨32, 7, (.load (.inst 5))⟩,
    ⟨66, 2, (.line 7)⟩,
    ⟨33, 7, (.sliceLen (.inst 0))⟩,
    ⟨34, 9, (.cmp .lt (.inst 32) (.inst 33))⟩,
    ⟨35, 2, (.block #[⟨36, 8, (.condBr (.inst 34) #[⟨37, 8, (.br 35 .void)⟩] #[⟨38, 8, (.call (.func "debug.FullPanic((function 'defaultPanic')).outOfBounds" true none) #[(.inst 32), (.inst 33)])⟩,
    ⟨39, 8, .unreach⟩])⟩])⟩,
    ⟨40, 11, (.sliceElemVal (.inst 0) (.inst 32))⟩,
    ⟨67, 2, (.line 7)⟩,
    ⟨41, 4, (.structFieldVal (.inst 40) 0)⟩,
    ⟨68, 2, (.line 7)⟩,
    ⟨42, 4, (.arith .add .checked (.inst 31) (.inst 41))⟩,
    ⟨43, 2, (.store (.inst 1) (.inst 42))⟩,
    ⟨69, 2, (.line 8)⟩,
    ⟨70, 2, (.dbg none none)⟩,
    ⟨71, 2, (.line 5)⟩,
    ⟨44, 7, (.load (.inst 5))⟩,
    ⟨72, 2, (.line 5)⟩,
    ⟨45, 7, (.arith .add .checked (.inst 44) (.int 7 (1 : Int)))⟩,
    ⟨46, 2, (.store (.inst 5) (.inst 45))⟩,
    ⟨47, 8, (.br 9 .void)⟩] #[⟨48, 8, (.br 7 .void)⟩])⟩])⟩,
    ⟨49, 8, (.repeat 8)⟩] env).run (Frame.setCell (Frame.setCell (Frame.setCell st 1 (some (Value.int false 32 s.t))) 3 (some (Value.int false 64 s.cost))) 5 (some (Value.int false 64 s.i)))).run m =
      (fun r => (mapRes enc_totalWeightedTardiness (fun s : Basic.totalWeightedTardinessLocals => (Frame.setCell (Frame.setCell (Frame.setCell st 1 (some (Value.int false 32 s.t))) 3 (some (Value.int false 64 s.cost))) 5 (some (Value.int false 64 s.i)))) r, m)) <$> (Zig.loop (Basic.totalWeightedTardiness.loop8 a0) Basic.totalWeightedTardiness.again8).run s := by
  unfold execLoop
  exact loop_comm_pure _ _ (Exit.again 8) Basic.totalWeightedTardiness.again8 enc_totalWeightedTardiness (fun s : Basic.totalWeightedTardinessLocals => (Frame.setCell (Frame.setCell (Frame.setCell st 1 (some (Value.int false 32 s.t))) 3 (some (Value.int false 64 s.cost))) 5 (some (Value.int false 64 s.i))))
    (fun s m => totalWeightedTardiness_loop8_body m₀ a0 p0 hs0 r0 args slots env st  h0 h1 h3 h5 s m)
    (by intro e; cases e <;> rfl) s m

theorem totalWeightedTardiness_loop8_exits (m₀ : Zig.Mem) (a0 : Array (struct_basic'Job)) (p0 : Zig.Slice) (hs0 : a0.size = p0.len.toNat) (r0 : readAt m₀ (Zig.readSlice (struct_basic'Job) 4 p0) = pure a0)  (s : Basic.totalWeightedTardinessLocals) (r : Basic.totalWeightedTardinessExit × Basic.totalWeightedTardinessLocals)
    (hr : ((Zig.loop (Basic.totalWeightedTardiness.loop8 a0) Basic.totalWeightedTardiness.again8).run s).run = some (.ok r)) :
    Exit.again 8 (enc_totalWeightedTardiness r.1) = false ∧ exitOk [7] [] (enc_totalWeightedTardiness r.1) = true := by
  let env : Env := (Env.set (Env.set (Env.set (Env.set (fun _ => none) 0 0 (Value.slice p0)) 1 3 (.cell 1 3 [])) 3 5 (.cell 3 5 [])) 5 6 (.cell 5 6 []))
  exact ok_transfer_pure (F := fun s : Basic.totalWeightedTardinessLocals => (Frame.setCell (Frame.setCell (Frame.setCell ({} : Frame) 1 (some (Value.int false 32 s.t))) 3 (some (Value.int false 64 s.cost))) 5 (some (Value.int false 64 s.i))))
    (fun m => totalWeightedTardiness_loop8_comm m₀ a0 p0 hs0 r0 [] [] env {}  (by simp [env, Env.set]) (by simp [env, Env.set]) (by simp [env, Env.set]) (by simp [env, Env.set]) s m)
    (execLoop_ok _ 8 _ env [7] [] (by simp [wfBody, wfInst, wfCases])) r hr

theorem totalWeightedTardiness_loop8 (m₀ : Zig.Mem) (a0 : Array (struct_basic'Job)) (args : List Value) (slots : List (InstId × Zig.Ptr)) (env : Env) (st : Frame) (B : Array Inst)
    (hB : B = #[⟨9, 2, (.block #[⟨58, 2, (.line 5)⟩,
    ⟨10, 7, (.load (.inst 5))⟩,
    ⟨59, 2, (.line 5)⟩,
    ⟨11, 7, (.sliceLen (.inst 0))⟩,
    ⟨12, 1, (.bitcast false (.inst 10))⟩,
    ⟨13, 1, (.bitcast false (.inst 11))⟩,
    ⟨14, 9, (.cmp .lt (.inst 12) (.inst 13))⟩,
    ⟨15, 8, (.condBr (.inst 14) #[⟨60, 2, (.line 6)⟩,
    ⟨16, 1, (.load (.inst 3))⟩,
    ⟨61, 2, (.line 6)⟩,
    ⟨17, 7, (.load (.inst 5))⟩,
    ⟨62, 2, (.line 6)⟩,
    ⟨18, 7, (.sliceLen (.inst 0))⟩,
    ⟨19, 9, (.cmp .lt (.inst 17) (.inst 18))⟩,
    ⟨20, 2, (.block #[⟨21, 8, (.condBr (.inst 19) #[⟨22, 8, (.br 20 .void)⟩] #[⟨23, 8, (.call (.func "debug.FullPanic((function 'defaultPanic')).outOfBounds" true none) #[(.inst 17), (.inst 18)])⟩,
    ⟨24, 8, .unreach⟩])⟩])⟩,
    ⟨25, 11, (.sliceElemVal (.inst 0) (.inst 17))⟩,
    ⟨26, 4, (.load (.inst 1))⟩,
    ⟨63, 2, (.line 6)⟩,
    ⟨27, 4, (.call (.func "basic.weightedTardiness" false none) #[(.inst 25), (.inst 26)])⟩,
    ⟨28, 1, (.intCast false (.inst 27))⟩,
    ⟨64, 2, (.line 6)⟩,
    ⟨29, 1, (.arith .add .checked (.inst 16) (.inst 28))⟩,
    ⟨30, 2, (.store (.inst 3) (.inst 29))⟩,
    ⟨65, 2, (.line 7)⟩,
    ⟨31, 4, (.load (.inst 1))⟩,
    ⟨32, 7, (.load (.inst 5))⟩,
    ⟨66, 2, (.line 7)⟩,
    ⟨33, 7, (.sliceLen (.inst 0))⟩,
    ⟨34, 9, (.cmp .lt (.inst 32) (.inst 33))⟩,
    ⟨35, 2, (.block #[⟨36, 8, (.condBr (.inst 34) #[⟨37, 8, (.br 35 .void)⟩] #[⟨38, 8, (.call (.func "debug.FullPanic((function 'defaultPanic')).outOfBounds" true none) #[(.inst 32), (.inst 33)])⟩,
    ⟨39, 8, .unreach⟩])⟩])⟩,
    ⟨40, 11, (.sliceElemVal (.inst 0) (.inst 32))⟩,
    ⟨67, 2, (.line 7)⟩,
    ⟨41, 4, (.structFieldVal (.inst 40) 0)⟩,
    ⟨68, 2, (.line 7)⟩,
    ⟨42, 4, (.arith .add .checked (.inst 31) (.inst 41))⟩,
    ⟨43, 2, (.store (.inst 1) (.inst 42))⟩,
    ⟨69, 2, (.line 8)⟩,
    ⟨70, 2, (.dbg none none)⟩,
    ⟨71, 2, (.line 5)⟩,
    ⟨44, 7, (.load (.inst 5))⟩,
    ⟨72, 2, (.line 5)⟩,
    ⟨45, 7, (.arith .add .checked (.inst 44) (.int 7 (1 : Int)))⟩,
    ⟨46, 2, (.store (.inst 5) (.inst 45))⟩,
    ⟨47, 8, (.br 9 .void)⟩] #[⟨48, 8, (.br 7 .void)⟩])⟩])⟩,
    ⟨49, 8, (.repeat 8)⟩])
    (h0 : env 0 = some (0, Value.slice (Value.toSlice (env.val 0)))) (h1 : env 1 = some (3, .cell 1 3 [])) (h3 : env 3 = some (5, .cell 3 5 [])) (h5 : env 5 = some (6, .cell 5 6 [])) (hs0 : a0.size = (Value.toSlice (env.val 0)).len.toNat) (r0 : readAt m₀ (Zig.readSlice (struct_basic'Job) 4 (Value.toSlice (env.val 0))) = pure a0)
    (hc1 : st.cells 1 = some (Value.int false 32 (Value.toBV 32 (st.cell 1)))) (hc3 : st.cells 3 = some (Value.int false 64 (Value.toBV 64 (st.cell 3)))) (hc5 : st.cells 5 = some (Value.int false 64 (Value.toBV 64 (st.cell 5)))) :
    (execLoop ⟨program, air_totalWeightedTardiness, args, (viewGen m₀), (view_totalWeightedTardiness a0), slots⟩ 8 B env).run st =
      StateT.lift (mapRes enc_totalWeightedTardiness (fun s : Basic.totalWeightedTardinessLocals => (Frame.setCell (Frame.setCell (Frame.setCell st 1 (some (Value.int false 32 s.t))) 3 (some (Value.int false 64 s.cost))) 5 (some (Value.int false 64 s.i)))) <$>
        (Zig.loop (Basic.totalWeightedTardiness.loop8 a0) Basic.totalWeightedTardiness.again8).run { (default : Basic.totalWeightedTardinessLocals) with t := (Value.toBV 32 (st.cell 1)), cost := (Value.toBV 64 (st.cell 3)), i := (Value.toBV 64 (st.cell 5)) }) := by
  subst hB
  have e : (Frame.setCell (Frame.setCell (Frame.setCell st 1 (some (Value.int false 32 { (default : Basic.totalWeightedTardinessLocals) with t := (Value.toBV 32 (st.cell 1)), cost := (Value.toBV 64 (st.cell 3)), i := (Value.toBV 64 (st.cell 5)) }.t))) 3 (some (Value.int false 64 { (default : Basic.totalWeightedTardinessLocals) with t := (Value.toBV 32 (st.cell 1)), cost := (Value.toBV 64 (st.cell 3)), i := (Value.toBV 64 (st.cell 5)) }.cost))) 5 (some (Value.int false 64 { (default : Basic.totalWeightedTardinessLocals) with t := (Value.toBV 32 (st.cell 1)), cost := (Value.toBV 64 (st.cell 3)), i := (Value.toBV 64 (st.cell 5)) }.i))) = st := by
    dsimp only
    rw [Frame.setCell_eq _ _ _ hc1, Frame.setCell_eq _ _ _ hc3, Frame.setCell_eq _ _ _ hc5]
  conv => lhs; rw [← e]
  apply StateT.ext; intro m
  rw [lift_map_run]
  exact totalWeightedTardiness_loop8_comm m₀ a0 (Value.toSlice (env.val 0)) hs0 r0 args slots env st  h0 h1 h3 h5 { (default : Basic.totalWeightedTardinessLocals) with t := (Value.toBV 32 (st.cell 1)), cost := (Value.toBV 64 (st.cell 3)), i := (Value.toBV 64 (st.cell 5)) } m

/-- `basic.totalWeightedTardiness` run with the items of its slices as a view equals the generated definition. -/
theorem totalWeightedTardiness_view (m₀ : Zig.Mem) (p0 : Zig.Slice) (a0 : Array (struct_basic'Job)) (hs0 : a0.size = p0.len.toNat) (r0 : readAt m₀ (Zig.readSlice (struct_basic'Job) 4 p0) = pure a0) (m : Zig.Mem) :
    (execFuncV program (viewGen m₀) (view_totalWeightedTardiness a0) air_totalWeightedTardiness [Value.slice p0]).run m =
      (fun v => ((Value.int false 64 v), m)) <$> Basic.totalWeightedTardiness a0 := by
  conv => rhs; rw [Basic.totalWeightedTardiness]
  simp (maxSteps := 2000000) only [air_totalWeightedTardiness_name, air_totalWeightedTardiness_dialect, air_totalWeightedTardiness_body, air_totalWeightedTardiness_types, air_totalWeightedTardiness_layouts, air_totalWeightedTardiness_params, air_totalWeightedTardiness_abiCalls, air_totalWeightedTardiness_ioModel, air_sem, enc_totalWeightedTardiness, policy_totalWeightedTardiness, entry_totalWeightedTardiness, frame_totalWeightedTardiness, source_6, callee_1, callee_2, bound_2, viewGen, typed_weightedTardiness_ok, execFuncV, view_totalWeightedTardiness, len_of_size hs0, hs0, r0, totalWeightedTardiness_loop8, Env.val, Frame.cell]
  all_goals repeat (first
    | with_reducible rfl
    | (refine bind_congr_ok _ _ (fun r hr => totalWeightedTardiness_loop8_exits m₀ a0 p0 hs0 r0  _ r hr) ?_
       rintro ⟨e, s⟩ ⟨ha, hk⟩
       cases e <;> simp (config := { failIfUnchanged := false }) (maxSteps := 2000000) only [air_totalWeightedTardiness_name, air_totalWeightedTardiness_dialect, air_totalWeightedTardiness_body, air_totalWeightedTardiness_types, air_totalWeightedTardiness_layouts, air_totalWeightedTardiness_params, air_totalWeightedTardiness_abiCalls, air_totalWeightedTardiness_ioModel, air_sem, enc_totalWeightedTardiness, policy_totalWeightedTardiness, entry_totalWeightedTardiness, frame_totalWeightedTardiness, source_6, callee_1, callee_2, bound_2, viewGen, typed_weightedTardiness_ok, execFuncV, view_totalWeightedTardiness, len_of_size hs0, hs0, r0, totalWeightedTardiness_loop8, Env.val, Frame.cell, Exit.again, exitOk] at ha hk ⊢)
    | (refine bind_congr fun _ => ?_)
    | (refine ite_congr rfl (fun _ => ?_) fun _ => ?_)
    | rfl)

/-- `basic.totalWeightedTardiness` at a caller: when its calls answer as `viewGen`, so does the function. -/
theorem totalWeightedTardiness_call (le : Bool) (call : Oracle)
    (hcall : ∀ n ∈ (["basic.weightedTardiness"] : List String), ∀ (m₀ : Zig.Mem) (args : List Value) (m : Zig.Mem), m₀.ClockWf →
      viewReady m₀ n args → UpToReads m₀ m →
      RelLe le (fun p q => p.1 = q.1 ∧ p.1.noPtr = true ∧ UpToReads m₀ p.2 ∧ q.2 = m₀)
        ((call n args).run m) ((viewGen m₀ n args).run m₀)) :
    ∀ (m₀ : Zig.Mem) (args : List Value) (m : Zig.Mem), m₀.ClockWf →
      viewReady m₀ "basic.totalWeightedTardiness" args → UpToReads m₀ m →
      RelLe le (fun p q => p.1 = q.1 ∧ p.1.noPtr = true ∧ UpToReads m₀ p.2 ∧ q.2 = m₀)
        ((execFunc program call air_totalWeightedTardiness args).run m) ((viewGen m₀ "basic.totalWeightedTardiness" args).run m₀) := by
  intro m₀ args m hwf
  by_cases h : typed_totalWeightedTardiness args = true
  ·
    replace h : argsOk air_totalWeightedTardiness [0] args = true := h
    obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
    obtain rfl := argsOk_nil h
    replace h0 : valOk (.ptr "slice" true 11) v0 = true := h0
    rw [valOk_slice h0]
    generalize v0.toSlice = p0
    intro hr hm
    simp only [viewReady] at hr
    obtain ⟨a0, r0⟩ := hr _ rfl
    obtain ⟨m0, l0⟩ := readAt_ok r0
    obtain ⟨v0, hs0, -⟩ := holds_of_readSlice (f := air_totalWeightedTardiness) (t := 11) (a := 4)
      (fun x => (struct_basic'Job.enc x)) l0 hwf (fun q al => by simp only [air_sem, source_6, callee_1, callee_2, bound_2])
      (fun size al h => by
        simp only [air_sem, source_6, callee_1, callee_2, bound_2, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        decide)
    rw [viewGen_totalWeightedTardiness m₀ p0 a0 r0]
    refine RelLe.answer ?_ (by intro v; first | rfl | (cases v <;> rfl))
    rw [← totalWeightedTardiness_view m₀ p0 a0 hs0 r0 m₀]
    refine execFunc_viewCalls le program air_totalWeightedTardiness _ call (viewGen m₀) (view_totalWeightedTardiness a0) viewTy_totalWeightedTardiness [⟨"basic.weightedTardiness", []⟩]
      (by simp only [roBody, Walk.everyBody, Walk.everyInst, Walk.everyCases, roInst, ViewCall.fits, argAt, air_sem, source_6, callee_1, callee_2, bound_2, view_totalWeightedTardiness, viewTy_totalWeightedTardiness,
          List.find?_cons, List.find?_nil, cond_true, cond_false, Option.isSome_some, List.any_cons, List.any_nil, Option.any_some])
      ⟨by simp [Value.noPtr, noPtr_ofOpt, struct_basic'Job.enc], ?_⟩ policy_totalWeightedTardiness (GlobalsRo.of_noBlocks (by decide) m₀) ?_ hm
    ·
      intro k items idx t hk ha
      simp only [view_totalWeightedTardiness] at hk
      split at hk
      · cases hk
        subst_vars
        rw [show argAt air_totalWeightedTardiness 0 = some (0, 0) from rfl] at ha
        cases ha
        exact ⟨p0, 4, rfl, rfl, v0, by simp [Value.noPtr, noPtr_ofOpt, struct_basic'Job.enc]⟩
      all_goals cases hk
    · intro c hc vs m hs hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · refine hcall "basic.weightedTardiness" (by decide) m₀ vs m hwf ?_ hm
        simp only [viewReady]
  · intro _ _
    simp only [viewGen, h, Bool.false_eq_true, ite_false]
    rw [execFunc]
    split
    · exact absurd ‹_› h
    · exact .inr relR_stuck

theorem totalWeightedTardiness_answer : ∀ (m₀ : Zig.Mem) (args : List Value) (m : Zig.Mem), m₀.ClockWf →
      viewReady m₀ "basic.totalWeightedTardiness" args → UpToReads m₀ m →
      RelLe false (fun p q => p.1 = q.1 ∧ p.1.noPtr = true ∧ UpToReads m₀ p.2 ∧ q.2 = m₀)
        ((run program "basic.totalWeightedTardiness" args).run m) ((viewGen m₀ "basic.totalWeightedTardiness" args).run m₀) := by
  intro m₀ args m hwf hr hm
  rw [run_of_lookup lookup_totalWeightedTardiness]
  refine totalWeightedTardiness_call false (run program) ?_ m₀ args m hwf hr hm
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl
  · exact weightedTardiness_answer

/-- `basic.totalWeightedTardiness`, called with the items its caller read (`Zig.readSlice`, from `m`): the program
has the generated definition's values and errors, and its memory is `m` up to read entries of
the running thread (`UpToReads`). -/
theorem totalWeightedTardiness_run (p0 : Zig.Slice) (m : Zig.Mem) (hwf : m.ClockWf)
    (a0 : Array (struct_basic'Job)) (m0 : Zig.Mem)
    (r0 : ((Zig.readSlice (struct_basic'Job) 4 p0).run m).run = some (.ok (a0, m0))) :
    RelR (fun p q => p.1 = q.1 ∧ UpToReads m p.2 ∧ q.2 = m)
      ((run program "basic.totalWeightedTardiness" [Value.slice p0]).run m)
      ((fun v => ((Value.int false 64 v), m)) <$> Basic.totalWeightedTardiness a0) := by
  have h := totalWeightedTardiness_answer m [Value.slice p0] m hwf
    (by simp only [viewReady]; exact (fun s h => by cases h; exact ⟨a0, readAt_of_run r0⟩)) (UpToReads.refl m)
  rw [viewGen_totalWeightedTardiness m p0 a0 (readAt_of_run r0)] at h
  exact relR_mono (relLe_false.1 h) fun _ _ h => ⟨h.1, h.2.2⟩

/-- The functions certified through a view of their slices, by fully qualified name. -/
def views : Table := [
  "basic.sum",
  "basic.totalWeightedTardiness"]

/-! ## The exported functions

`<f>_raw` is the theorem of `<f>` about the function before every Canon rewrite. By function:

* `basic.absDiff` raw: an equality
* `basic.clampAdd` raw: an equality
* `basic.classify` raw: an equality
* `basic.scale` raw: an equality
* `basic.sum` raw: an equality
* `basic.tardiness` raw: an equality
* `basic.totalWeightedTardiness` raw: an equality
* `basic.weightedTardiness` raw: an equality
-/

/-- `basic.absDiff` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_0 : Func :=
  { source_0 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 0, (.arg 1)⟩,
    ⟨2, 2, (.line 2)⟩,
    ⟨3, 2, (.block #[⟨4, 3, (.cmp .gt (.inst 0) (.inst 1))⟩,
    ⟨12, 4, (.condBr (.inst 4) #[⟨5, 2, (.line 2)⟩,
    ⟨6, 0, (.arith .sub .checked (.inst 0) (.inst 1))⟩,
    ⟨7, 2, (.line 2)⟩,
    ⟨8, 1, (.intCast true (.inst 6))⟩,
    ⟨9, 2, (.line 2)⟩,
    ⟨10, 4, (.ret (.inst 8))⟩] #[⟨11, 4, (.br 3 .void)⟩])⟩])⟩,
    ⟨13, 2, (.line 3)⟩,
    ⟨14, 0, (.arith .sub .checked (.inst 1) (.inst 0))⟩,
    ⟨15, 2, (.line 3)⟩,
    ⟨16, 1, (.intCast true (.inst 14))⟩,
    ⟨17, 2, (.line 3)⟩,
    ⟨18, 4, (.ret (.inst 16))⟩] }

/-- `basic.clampAdd` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_1 : Func :=
  { source_1 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 0, (.arg 1)⟩,
    ⟨2, 1, (.line 2)⟩,
    ⟨3, 0, (.arith .add .sat (.inst 0) (.inst 1))⟩,
    ⟨4, 1, (.line 2)⟩,
    ⟨5, 2, (.ret (.inst 3))⟩] }

/-- `basic.classify` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_2 : Func :=
  { source_2 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 1, (.line 2)⟩,
    ⟨2, 0, (.block #[⟨6, 2, (.switchBr (.inst 0) #[{ items := #[(.int 0 (0 : Int))], ranges := #[], body := #[⟨3, 2, (.br 2 (.int 0 (0 : Int)))⟩] }, { items := #[], ranges := #[((.int 0 (1 : Int)), (.int 0 (9 : Int)))], body := #[⟨4, 2, (.br 2 (.int 0 (1 : Int)))⟩] }] #[⟨5, 2, (.br 2 (.int 0 (2 : Int)))⟩])⟩])⟩,
    ⟨7, 1, (.line 2)⟩,
    ⟨8, 2, (.ret (.inst 2))⟩] }

/-- `basic.scale` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_3 : Func :=
  { source_3 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 1, (.arg 1)⟩,
    ⟨2, 2, (.line 2)⟩,
    ⟨3, 0, (.intCast false (.inst 1))⟩,
    ⟨4, 0, (.arith .mul .checked (.inst 0) (.inst 3))⟩,
    ⟨5, 2, (.line 2)⟩,
    ⟨6, 3, (.ret (.inst 4))⟩] }

/-- `basic.sum` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_4 : Func :=
  { source_4 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 2, (.line 2)⟩,
    ⟨2, 3, .alloc⟩,
    ⟨3, 2, (.store (.inst 2) (.int 1 (0 : Int)))⟩,
    ⟨4, 2, (.dbg (some "total") (some (.inst 2)))⟩,
    ⟨5, 4, .alloc⟩,
    ⟨6, 2, (.store (.inst 5) (.int 5 (0 : Int)))⟩,
    ⟨7, 2, (.line 3)⟩,
    ⟨8, 5, (.sliceLen (.inst 0))⟩,
    ⟨9, 2, (.block #[⟨10, 6, (.loop #[⟨11, 5, (.load (.inst 5))⟩,
    ⟨12, 2, (.block #[⟨13, 1, (.bitcast false (.inst 11))⟩,
    ⟨14, 1, (.bitcast false (.inst 8))⟩,
    ⟨15, 7, (.cmp .lt (.inst 13) (.inst 14))⟩,
    ⟨28, 6, (.condBr (.inst 15) #[⟨16, 8, (.sliceElemVal (.inst 0) (.inst 11))⟩,
    ⟨17, 2, (.dbg (some "x") (some (.inst 16)))⟩,
    ⟨18, 2, (.line 3)⟩,
    ⟨19, 1, (.load (.inst 2))⟩,
    ⟨20, 1, (.intCast false (.inst 16))⟩,
    ⟨21, 2, (.line 3)⟩,
    ⟨22, 1, (.arith .add .checked (.inst 19) (.inst 20))⟩,
    ⟨23, 2, (.store (.inst 2) (.inst 22))⟩,
    ⟨24, 2, (.line 3)⟩,
    ⟨25, 2, (.dbg none none)⟩,
    ⟨26, 6, (.br 12 .void)⟩] #[⟨27, 6, (.br 9 .void)⟩])⟩])⟩,
    ⟨29, 5, (.arith .add .unchecked (.inst 11) (.int 5 (1 : Int)))⟩,
    ⟨30, 2, (.store (.inst 5) (.inst 29))⟩,
    ⟨31, 6, (.repeat 10)⟩])⟩])⟩,
    ⟨32, 2, (.line 4)⟩,
    ⟨33, 1, (.load (.inst 2))⟩,
    ⟨34, 2, (.line 4)⟩,
    ⟨35, 6, (.ret (.inst 33))⟩] }

/-- `basic.tardiness` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_5 : Func :=
  { source_5 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 0, (.arg 1)⟩,
    ⟨2, 1, (.line 2)⟩,
    ⟨3, 0, (.block #[⟨4, 2, (.cmp .gt (.inst 0) (.inst 1))⟩,
    ⟨9, 3, (.condBr (.inst 4) #[⟨5, 1, (.line 2)⟩,
    ⟨6, 0, (.arith .sub .checked (.inst 0) (.inst 1))⟩,
    ⟨7, 3, (.br 3 (.inst 6))⟩] #[⟨8, 3, (.br 3 (.int 0 (0 : Int)))⟩])⟩])⟩,
    ⟨10, 1, (.line 2)⟩,
    ⟨11, 3, (.ret (.inst 3))⟩] }

/-- `basic.totalWeightedTardiness` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_6 : Func :=
  { source_6 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 2, (.line 2)⟩,
    ⟨2, 3, .alloc⟩,
    ⟨3, 2, (.store (.inst 2) (.int 4 (0 : Int)))⟩,
    ⟨4, 2, (.dbg (some "t") (some (.inst 2)))⟩,
    ⟨5, 2, (.line 3)⟩,
    ⟨6, 5, .alloc⟩,
    ⟨7, 2, (.store (.inst 6) (.int 1 (0 : Int)))⟩,
    ⟨8, 2, (.dbg (some "cost") (some (.inst 6)))⟩,
    ⟨9, 2, (.line 4)⟩,
    ⟨10, 6, .alloc⟩,
    ⟨11, 2, (.store (.inst 10) (.int 7 (0 : Int)))⟩,
    ⟨12, 2, (.dbg (some "i") (some (.inst 10)))⟩,
    ⟨13, 2, (.block #[⟨14, 8, (.loop #[⟨15, 2, (.block #[⟨16, 2, (.line 5)⟩,
    ⟨17, 7, (.load (.inst 10))⟩,
    ⟨18, 2, (.line 5)⟩,
    ⟨19, 7, (.sliceLen (.inst 0))⟩,
    ⟨20, 1, (.bitcast false (.inst 17))⟩,
    ⟨21, 1, (.bitcast false (.inst 19))⟩,
    ⟨22, 9, (.cmp .lt (.inst 20) (.inst 21))⟩,
    ⟨71, 8, (.condBr (.inst 22) #[⟨24, 2, (.line 6)⟩,
    ⟨25, 1, (.load (.inst 6))⟩,
    ⟨26, 2, (.line 6)⟩,
    ⟨27, 7, (.load (.inst 10))⟩,
    ⟨28, 2, (.line 6)⟩,
    ⟨29, 7, (.sliceLen (.inst 0))⟩,
    ⟨30, 9, (.cmp .lt (.inst 27) (.inst 29))⟩,
    ⟨33, 2, (.block #[⟨34, 8, (.condBr (.inst 30) #[⟨35, 8, (.br 33 .void)⟩] #[⟨31, 8, (.call (.func "debug.FullPanic((function 'defaultPanic')).outOfBounds" true none) #[(.inst 27), (.inst 29)])⟩,
    ⟨32, 8, .unreach⟩])⟩])⟩,
    ⟨36, 11, (.sliceElemVal (.inst 0) (.inst 27))⟩,
    ⟨37, 4, (.load (.inst 2))⟩,
    ⟨38, 2, (.line 6)⟩,
    ⟨39, 4, (.call (.func "basic.weightedTardiness" false none) #[(.inst 36), (.inst 37)])⟩,
    ⟨40, 1, (.intCast false (.inst 39))⟩,
    ⟨41, 2, (.line 6)⟩,
    ⟨42, 1, (.arith .add .checked (.inst 25) (.inst 40))⟩,
    ⟨43, 2, (.store (.inst 6) (.inst 42))⟩,
    ⟨44, 2, (.line 7)⟩,
    ⟨45, 4, (.load (.inst 2))⟩,
    ⟨46, 7, (.load (.inst 10))⟩,
    ⟨47, 2, (.line 7)⟩,
    ⟨48, 7, (.sliceLen (.inst 0))⟩,
    ⟨49, 9, (.cmp .lt (.inst 46) (.inst 48))⟩,
    ⟨52, 2, (.block #[⟨53, 8, (.condBr (.inst 49) #[⟨54, 8, (.br 52 .void)⟩] #[⟨50, 8, (.call (.func "debug.FullPanic((function 'defaultPanic')).outOfBounds" true none) #[(.inst 46), (.inst 48)])⟩,
    ⟨51, 8, .unreach⟩])⟩])⟩,
    ⟨55, 11, (.sliceElemVal (.inst 0) (.inst 46))⟩,
    ⟨56, 2, (.line 7)⟩,
    ⟨57, 4, (.structFieldVal (.inst 55) 0)⟩,
    ⟨58, 2, (.line 7)⟩,
    ⟨59, 4, (.arith .add .checked (.inst 45) (.inst 57))⟩,
    ⟨60, 2, (.store (.inst 2) (.inst 59))⟩,
    ⟨61, 2, (.line 8)⟩,
    ⟨62, 2, (.dbg none none)⟩,
    ⟨64, 2, (.line 5)⟩,
    ⟨65, 7, (.load (.inst 10))⟩,
    ⟨66, 2, (.line 5)⟩,
    ⟨67, 7, (.arith .add .checked (.inst 65) (.int 7 (1 : Int)))⟩,
    ⟨68, 2, (.store (.inst 10) (.inst 67))⟩,
    ⟨69, 8, (.br 15 .void)⟩] #[⟨70, 8, (.br 13 .void)⟩])⟩])⟩,
    ⟨72, 8, (.repeat 14)⟩])⟩])⟩,
    ⟨73, 2, (.line 9)⟩,
    ⟨74, 1, (.load (.inst 6))⟩,
    ⟨75, 2, (.line 9)⟩,
    ⟨76, 8, (.ret (.inst 74))⟩] }

/-- `basic.weightedTardiness` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_7 : Func :=
  { source_7 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 1, (.arg 1)⟩,
    ⟨2, 2, (.line 2)⟩,
    ⟨3, 1, (.structFieldVal (.inst 0) 0)⟩,
    ⟨4, 2, (.line 2)⟩,
    ⟨5, 1, (.arith .add .checked (.inst 1) (.inst 3))⟩,
    ⟨6, 2, (.dbg (some "end") (some (.inst 5)))⟩,
    ⟨7, 2, (.line 3)⟩,
    ⟨8, 1, (.structFieldVal (.inst 0) 1)⟩,
    ⟨9, 2, (.line 3)⟩,
    ⟨10, 1, (.call (.func "basic.tardiness" false none) #[(.inst 5), (.inst 8)])⟩,
    ⟨11, 2, (.line 3)⟩,
    ⟨12, 4, (.structFieldVal (.inst 0) 2)⟩,
    ⟨13, 2, (.line 3)⟩,
    ⟨14, 1, (.intCast false (.inst 12))⟩,
    ⟨15, 1, (.arith .mul .checked (.inst 10) (.inst 14))⟩,
    ⟨16, 2, (.line 3)⟩,
    ⟨17, 5, (.ret (.inst 15))⟩] }

/-- The exported program. -/
def rawProgram : Program := { program with funcs := #[raw_0, raw_1, raw_2, raw_3, raw_4, raw_5, raw_6, raw_7] }

instance : Models rawProgram := .empty rfl

/-- The two programs differ in the bodies of their functions only. -/
theorem rawShells : program.funcs.toList.map shell = rawProgram.funcs.toList.map shell := rfl

theorem rawAlike : Alike rawProgram program :=
  .of_shells rawShells rfl (.inl rfl)

/-- The steps from `raw_0` to `source_0`. -/
def rawSteps_0 : List Step := [(.rename (.node (.node (.node (.node .nil 0 0 .nil) 1 1 (.node .nil 2 12 (.node .nil 3 2 .nil))) 4 3 (.node (.node .nil 5 13 .nil) 6 5 (.node .nil 7 14 (.node .nil 8 6 .nil)))) 9 15 (.node (.node (.node .nil 10 7 .nil) 11 8 (.node .nil 12 4 (.node .nil 13 16 .nil))) 14 9 (.node (.node .nil 15 17 .nil) 16 10 (.node .nil 17 18 (.node .nil 18 11 .nil))))) (.node (.node (.node (.node .nil 0 0 .nil) 1 1 (.node .nil 2 3 (.node .nil 3 4 .nil))) 4 12 (.node (.node .nil 5 6 .nil) 6 8 (.node .nil 7 10 (.node .nil 8 11 .nil)))) 9 14 (.node (.node (.node .nil 10 16 .nil) 11 18 (.node .nil 12 2 (.node .nil 13 5 .nil))) 14 7 (.node (.node .nil 15 9 .nil) 16 13 (.node .nil 17 15 (.node .nil 18 17 .nil))))) 19)]

/-- The steps from `raw_1` to `source_1`. -/
def rawSteps_1 : List Step := [(.rename (.node (.node .nil 0 0 (.node .nil 1 1 .nil)) 2 4 (.node (.node .nil 3 2 .nil) 4 5 (.node .nil 5 3 .nil))) (.node (.node .nil 0 0 (.node .nil 1 1 .nil)) 2 3 (.node (.node .nil 3 5 .nil) 4 2 (.node .nil 5 4 .nil))) 6)]

/-- The steps from `raw_2` to `source_2`. -/
def rawSteps_2 : List Step := [(.rename (.node (.node (.node .nil 0 0 .nil) 1 7 (.node .nil 2 1 (.node .nil 3 4 .nil))) 4 5 (.node (.node .nil 5 3 .nil) 6 2 (.node .nil 7 8 (.node .nil 8 6 .nil)))) (.node (.node (.node .nil 0 0 .nil) 1 2 (.node .nil 2 6 (.node .nil 3 5 .nil))) 4 3 (.node (.node .nil 5 4 .nil) 6 8 (.node .nil 7 1 (.node .nil 8 7 .nil)))) 9)]

/-- The steps from `raw_3` to `source_3`. -/
def rawSteps_3 : List Step := [(.rename (.node (.node (.node .nil 0 0 .nil) 1 1 (.node .nil 2 5 .nil)) 3 2 (.node (.node .nil 4 3 .nil) 5 6 (.node .nil 6 4 .nil))) (.node (.node (.node .nil 0 0 .nil) 1 1 (.node .nil 2 3 .nil)) 3 4 (.node (.node .nil 4 6 .nil) 5 2 (.node .nil 6 5 .nil))) 7)]

/-- The steps from `raw_4` to `source_4`. -/
def rawSteps_4 : List Step := [(.rename (.node (.node (.node (.node (.node .nil 0 0 .nil) 1 26 (.node .nil 2 1 .nil)) 3 2 (.node (.node .nil 4 27 .nil) 5 3 (.node .nil 6 4 (.node .nil 7 28 .nil)))) 8 5 (.node (.node (.node .nil 9 6 .nil) 10 7 (.node .nil 11 8 .nil)) 12 9 (.node (.node .nil 13 10 .nil) 14 11 (.node .nil 15 12 (.node .nil 16 14 .nil))))) 17 29 (.node (.node (.node (.node .nil 18 30 .nil) 19 15 (.node .nil 20 16 .nil)) 21 31 (.node (.node .nil 22 17 .nil) 23 18 (.node .nil 24 32 (.node .nil 25 33 .nil)))) 26 19 (.node (.node (.node .nil 27 20 .nil) 28 13 (.node .nil 29 21 (.node .nil 30 22 .nil))) 31 23 (.node (.node .nil 32 34 .nil) 33 24 (.node .nil 34 35 (.node .nil 35 25 .nil)))))) (.node (.node (.node (.node (.node .nil 0 0 .nil) 1 2 (.node .nil 2 3 .nil)) 3 5 (.node (.node .nil 4 6 .nil) 5 8 (.node .nil 6 9 (.node .nil 7 10 .nil)))) 8 11 (.node (.node (.node .nil 9 12 .nil) 10 13 (.node .nil 11 14 .nil)) 12 15 (.node (.node .nil 13 28 .nil) 14 16 (.node .nil 15 19 (.node .nil 16 20 .nil))))) 17 22 (.node (.node (.node (.node .nil 18 23 .nil) 19 26 (.node .nil 20 27 .nil)) 21 29 (.node (.node .nil 22 30 .nil) 23 31 (.node .nil 24 33 (.node .nil 25 35 .nil)))) 26 1 (.node (.node (.node .nil 27 4 .nil) 28 7 (.node .nil 29 17 (.node .nil 30 18 .nil))) 31 21 (.node (.node .nil 32 24 .nil) 33 25 (.node .nil 34 32 (.node .nil 35 34 .nil)))))) 36)]

/-- The steps from `raw_5` to `source_5`. -/
def rawSteps_5 : List Step := [(.rename (.node (.node (.node .nil 0 0 (.node .nil 1 1 .nil)) 2 9 (.node .nil 3 2 (.node .nil 4 3 .nil))) 5 10 (.node (.node .nil 6 5 (.node .nil 7 6 .nil)) 8 7 (.node (.node .nil 9 4 .nil) 10 11 (.node .nil 11 8 .nil)))) (.node (.node (.node .nil 0 0 (.node .nil 1 1 .nil)) 2 3 (.node .nil 3 4 (.node .nil 4 9 .nil))) 5 6 (.node (.node .nil 6 7 (.node .nil 7 8 .nil)) 8 11 (.node (.node .nil 9 2 .nil) 10 5 (.node .nil 11 10 .nil)))) 12)]

/-- The steps from `raw_6` to `source_6`. -/
def rawSteps_6 : List Step := [(.rename (.node (.node (.node (.node (.node (.node .nil 0 0 .nil) 1 52 (.node .nil 2 1 .nil)) 3 2 (.node (.node .nil 4 53 .nil) 5 54 (.node .nil 6 3 (.node .nil 7 4 .nil)))) 8 55 (.node (.node (.node .nil 9 56 .nil) 10 5 (.node .nil 11 6 (.node .nil 12 57 .nil))) 13 7 (.node (.node .nil 14 8 .nil) 15 9 (.node .nil 16 58 (.node .nil 17 10 .nil))))) 18 59 (.node (.node (.node (.node .nil 19 11 .nil) 20 12 (.node .nil 21 13 .nil)) 22 14 (.node (.node .nil 24 60 .nil) 25 16 (.node .nil 26 61 (.node .nil 27 17 .nil)))) 28 62 (.node (.node (.node .nil 29 18 .nil) 30 19 (.node .nil 31 23 (.node .nil 32 24 .nil))) 33 20 (.node (.node .nil 34 21 .nil) 35 22 (.node .nil 36 25 (.node .nil 37 26 .nil)))))) 38 63 (.node (.node (.node (.node (.node .nil 39 27 .nil) 40 28 (.node .nil 41 64 .nil)) 42 29 (.node (.node .nil 43 30 .nil) 44 65 (.node .nil 45 31 (.node .nil 46 32 .nil)))) 47 66 (.node (.node (.node .nil 48 33 .nil) 49 34 (.node .nil 50 38 (.node .nil 51 39 .nil))) 52 35 (.node (.node .nil 53 36 .nil) 54 37 (.node .nil 55 40 (.node .nil 56 67 .nil))))) 57 41 (.node (.node (.node (.node .nil 58 68 .nil) 59 42 (.node .nil 60 43 .nil)) 61 69 (.node (.node .nil 62 70 .nil) 64 71 (.node .nil 65 44 (.node .nil 66 72 .nil)))) 67 45 (.node (.node (.node .nil 68 46 .nil) 69 47 (.node .nil 70 48 (.node .nil 71 15 .nil))) 72 49 (.node (.node .nil 73 73 .nil) 74 50 (.node .nil 75 74 (.node .nil 76 51 .nil))))))) (.node (.node (.node (.node (.node (.node .nil 0 0 .nil) 1 2 (.node .nil 2 3 .nil)) 3 6 (.node (.node .nil 4 7 .nil) 5 10 (.node .nil 6 11 (.node .nil 7 13 .nil)))) 8 14 (.node (.node (.node .nil 9 15 .nil) 10 17 (.node .nil 11 19 (.node .nil 12 20 .nil))) 13 21 (.node (.node .nil 14 22 .nil) 15 71 (.node .nil 16 25 (.node .nil 17 27 .nil))))) 18 29 (.node (.node (.node (.node .nil 19 30 .nil) 20 33 (.node .nil 21 34 .nil)) 22 35 (.node (.node .nil 23 31 .nil) 24 32 (.node .nil 25 36 (.node .nil 26 37 .nil)))) 27 39 (.node (.node (.node .nil 28 40 .nil) 29 42 (.node .nil 30 43 (.node .nil 31 45 .nil))) 32 46 (.node (.node .nil 33 48 .nil) 34 49 (.node .nil 35 52 (.node .nil 36 53 .nil)))))) 37 54 (.node (.node (.node (.node (.node .nil 38 50 .nil) 39 51 (.node .nil 40 55 .nil)) 41 57 (.node (.node .nil 42 59 .nil) 43 60 (.node .nil 44 65 (.node .nil 45 67 .nil)))) 46 68 (.node (.node (.node .nil 47 69 .nil) 48 70 (.node .nil 49 72 (.node .nil 50 74 .nil))) 51 76 (.node (.node .nil 52 1 .nil) 53 4 (.node .nil 54 5 (.node .nil 55 8 .nil))))) 56 9 (.node (.node (.node (.node .nil 57 12 .nil) 58 16 (.node .nil 59 18 .nil)) 60 24 (.node (.node .nil 61 26 .nil) 62 28 (.node .nil 63 38 (.node .nil 64 41 .nil)))) 65 44 (.node (.node (.node .nil 66 47 .nil) 67 56 (.node .nil 68 58 (.node .nil 69 61 .nil))) 70 62 (.node (.node .nil 71 64 .nil) 72 66 (.node .nil 73 73 (.node .nil 74 75 .nil))))))) 75)]

/-- The steps from `raw_7` to `source_7`. -/
def rawSteps_7 : List Step := [(.rename (.node (.node (.node (.node .nil 0 0 .nil) 1 1 (.node .nil 2 10 .nil)) 3 2 (.node (.node .nil 4 11 .nil) 5 3 (.node .nil 6 12 (.node .nil 7 13 .nil)))) 8 4 (.node (.node (.node .nil 9 14 .nil) 10 5 (.node .nil 11 15 (.node .nil 12 6 .nil))) 13 16 (.node (.node .nil 14 7 .nil) 15 8 (.node .nil 16 17 (.node .nil 17 9 .nil))))) (.node (.node (.node (.node .nil 0 0 .nil) 1 1 (.node .nil 2 3 .nil)) 3 5 (.node (.node .nil 4 8 .nil) 5 10 (.node .nil 6 12 (.node .nil 7 14 .nil)))) 8 15 (.node (.node (.node .nil 9 17 .nil) 10 2 (.node .nil 11 4 (.node .nil 12 6 .nil))) 13 7 (.node (.node .nil 14 9 .nil) 15 11 (.node .nil 16 13 (.node .nil 17 16 .nil))))) 18)]

attribute [local cbv_eval] callee_1

set_option maxHeartbeats 1112000 in
set_option cbv.maxSteps 1880000 in
set_option maxRecDepth 12900 in
/-- The steps from exported functions to the canonical ones, evaluated, and the names that each calls. -/
theorem raw_steps_0 :
    Walk.everyBody (callsTo false []) source_0.body.toList = true ∧
    Step.chain .eq rawSteps_0 raw_0 = Step.chain .eq [] source_0 ∧
    Walk.everyBody (callsTo false []) raw_0.body.toList = true ∧
    Walk.everyBody (callsTo false []) source_1.body.toList = true ∧
    Step.chain .eq rawSteps_1 raw_1 = Step.chain .eq [] source_1 ∧
    Walk.everyBody (callsTo false []) raw_1.body.toList = true ∧
    Walk.everyBody (callsTo false []) source_2.body.toList = true ∧
    Step.chain .eq rawSteps_2 raw_2 = Step.chain .eq [] source_2 ∧
    Walk.everyBody (callsTo false []) raw_2.body.toList = true ∧
    Walk.everyBody (callsTo false []) source_3.body.toList = true ∧
    Step.chain .eq rawSteps_3 raw_3 = Step.chain .eq [] source_3 ∧
    Walk.everyBody (callsTo false []) raw_3.body.toList = true ∧
    Walk.everyBody (callsTo false []) source_4.body.toList = true ∧
    Step.chain .eq rawSteps_4 raw_4 = Step.chain .eq [] source_4 ∧
    Walk.everyBody (callsTo false []) raw_4.body.toList = true ∧
    Walk.everyBody (callsTo false []) source_5.body.toList = true ∧
    Step.chain .eq rawSteps_5 raw_5 = Step.chain .eq [] source_5 ∧
    Walk.everyBody (callsTo false []) raw_5.body.toList = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cbv

set_option maxHeartbeats 1144000 in
set_option cbv.maxSteps 1960000 in
set_option maxRecDepth 13300 in
/-- The steps from exported functions to the canonical ones, evaluated, and the names that each calls. -/
theorem raw_steps_1 :
    Walk.everyBody (callsTo false ["debug.FullPanic((function 'defaultPanic')).outOfBounds", "basic.weightedTardiness"]) source_6.body.toList = true ∧
    Step.chain .eq rawSteps_6 raw_6 = Step.chain .eq [] source_6 ∧
    Walk.everyBody (callsTo false ["debug.FullPanic((function 'defaultPanic')).outOfBounds", "basic.weightedTardiness"]) raw_6.body.toList = true ∧
    Walk.everyBody (callsTo false ["basic.tardiness"]) source_7.body.toList = true ∧
    Step.chain .eq rawSteps_7 raw_7 = Step.chain .eq [] source_7 ∧
    Walk.everyBody (callsTo false ["basic.tardiness"]) raw_7.body.toList = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cbv

theorem raw_bound_0 : Bound .eq raw_0 source_0 :=
  Step.bound_of_chain _ _ raw_steps_0.2.1 rfl

theorem raw_bound_1 : Bound .eq raw_1 source_1 :=
  Step.bound_of_chain _ _ raw_steps_0.2.2.2.2.1 rfl

theorem raw_bound_2 : Bound .eq raw_2 source_2 :=
  Step.bound_of_chain _ _ raw_steps_0.2.2.2.2.2.2.2.1 rfl

theorem raw_bound_3 : Bound .eq raw_3 source_3 :=
  Step.bound_of_chain _ _ raw_steps_0.2.2.2.2.2.2.2.2.2.2.1 rfl

theorem raw_bound_4 : Bound .eq raw_4 source_4 :=
  Step.bound_of_chain _ _ raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl

theorem raw_bound_5 : Bound .eq raw_5 source_5 :=
  Step.bound_of_chain _ _ raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl

theorem raw_bound_6 : Bound .eq raw_6 source_6 :=
  Step.bound_of_chain _ _ raw_steps_1.2.1 rfl

theorem raw_bound_7 : Bound .eq raw_7 source_7 :=
  Step.bound_of_chain _ _ raw_steps_1.2.2.2.2.1 rfl

theorem rawRefs : _root_.Air2Lean.Eval.refs program.funcs = _root_.Air2Lean.Eval.refs rawProgram.funcs :=
  refs_of_shells rawShells

-- The exported program's step policy.
theorem rawPolicies_row_0 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_0
    ⟨2, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_1 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_1
    ⟨3, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_2 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_2
    ⟨4, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_3 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_3
    ⟨1, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_4 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_4
    ⟨0, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_5 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_5
    ⟨5, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_6 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_6
    ⟨7, false, false, false, false, [6], [], [8, 6, 8]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_7 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_7
    ⟨6, false, false, false, false, [5], [], [5]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_all : _root_.Air2Lean.Eval.Rows policies_codes (_root_.Air2Lean.Eval.refs program.funcs) rawProgram.funcs.toList policies_rows :=
  ⟨rawPolicies_row_0, rawPolicies_row_1, rawPolicies_row_2, rawPolicies_row_3, rawPolicies_row_4, rawPolicies_row_5, rawPolicies_row_6, rawPolicies_row_7, trivial⟩

theorem rawPolicies : rawProgram.tickPolicies =
    #[("basic.absDiff", { loop := false, entry := false, frame := false }),
      ("basic.clampAdd", { loop := false, entry := false, frame := false }),
      ("basic.classify", { loop := false, entry := false, frame := false }),
      ("basic.scale", { loop := false, entry := false, frame := false }),
      ("basic.sum", { loop := false, entry := false, frame := false }),
      ("basic.tardiness", { loop := false, entry := false, frame := false }),
      ("basic.totalWeightedTardiness", { loop := false, entry := false, frame := false }),
      ("basic.weightedTardiness", { loop := false, entry := false, frame := false })] :=
  _root_.Air2Lean.Eval.tickPolicies_of policies_order rawRefs rawPolicies_all
    (by decide +kernel) (by decide +kernel) rfl policies_table

theorem rawFuncs_names : (rawProgram.funcs.toList.map (·.name)).Nodup := names_of_shells rawShells policies_names

theorem rawLookup_0 : rawProgram.lookup "basic.absDiff" = some raw_0 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 0 rfl rfl
theorem rawTick_0 : rawProgram.tickPolicy "basic.absDiff" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 0 rfl
theorem rawLookup_1 : rawProgram.lookup "basic.clampAdd" = some raw_1 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 1 rfl rfl
theorem rawTick_1 : rawProgram.tickPolicy "basic.clampAdd" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 1 rfl
theorem rawLookup_2 : rawProgram.lookup "basic.classify" = some raw_2 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 2 rfl rfl
theorem rawTick_2 : rawProgram.tickPolicy "basic.classify" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 2 rfl
theorem rawLookup_3 : rawProgram.lookup "basic.scale" = some raw_3 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 3 rfl rfl
theorem rawTick_3 : rawProgram.tickPolicy "basic.scale" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 3 rfl
theorem rawLookup_4 : rawProgram.lookup "basic.sum" = some raw_4 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 4 rfl rfl
theorem rawTick_4 : rawProgram.tickPolicy "basic.sum" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 4 rfl
theorem rawLookup_5 : rawProgram.lookup "basic.tardiness" = some raw_5 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 5 rfl rfl
theorem rawTick_5 : rawProgram.tickPolicy "basic.tardiness" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 5 rfl
theorem rawLookup_6 : rawProgram.lookup "basic.totalWeightedTardiness" = some raw_6 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 6 rfl rfl
theorem rawTick_6 : rawProgram.tickPolicy "basic.totalWeightedTardiness" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 6 rfl
theorem rawLookup_7 : rawProgram.lookup "basic.weightedTardiness" = some raw_7 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 7 rfl rfl
theorem rawTick_7 : rawProgram.tickPolicy "basic.weightedTardiness" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 7 rfl

def rawNames_eq : Table := ["basic.absDiff", "basic.clampAdd", "basic.classify", "basic.scale", "basic.sum", "basic.tardiness", "basic.totalWeightedTardiness", "basic.weightedTardiness"]

def rawCalled_eq : Table := rawNames_eq

theorem raw_run_eq {n : String} (hn : n ∈ rawNames_eq) (args : List Value) :
    (run rawProgram n args) = (run program n args) :=
  have h : Linked .eq rawProgram program rawNames_eq := ⟨⟨raw_0, source_0, rawLookup_0, lookup_absDiff, raw_bound_0.mono (by decide)⟩, ⟨⟨raw_1, source_1, rawLookup_1, lookup_clampAdd, raw_bound_1.mono (by decide)⟩, ⟨⟨raw_2, source_2, rawLookup_2, lookup_classify, raw_bound_2.mono (by decide)⟩, ⟨⟨raw_3, source_3, rawLookup_3, lookup_scale, raw_bound_3.mono (by decide)⟩, ⟨⟨raw_4, source_4, rawLookup_4, lookup_sum, raw_bound_4.mono (by decide)⟩, ⟨⟨raw_5, source_5, rawLookup_5, lookup_tardiness, raw_bound_5.mono (by decide)⟩, ⟨⟨raw_6, source_6, rawLookup_6, lookup_totalWeightedTardiness, raw_bound_6.mono (by decide)⟩, ⟨⟨raw_7, source_7, rawLookup_7, lookup_weightedTardiness, raw_bound_7.mono (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩
  run_linked (r := .eq) (called := rawCalled_eq) h rawAlike (samePolicy_of ⟨rawTick_0.trans tick_absDiff.symm, ⟨rawTick_1.trans tick_clampAdd.symm, ⟨rawTick_2.trans tick_classify.symm, ⟨rawTick_3.trans tick_scale.symm, ⟨rawTick_4.trans tick_sum.symm, ⟨rawTick_5.trans tick_tardiness.symm, ⟨rawTick_6.trans tick_totalWeightedTardiness.symm, ⟨rawTick_7.trans tick_weightedTardiness.symm, trivial⟩⟩⟩⟩⟩⟩⟩⟩)
    (closed_of_calls ⟨⟨raw_0, false, _, rawLookup_0, raw_steps_0.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_1, false, _, rawLookup_1, raw_steps_0.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_2, false, _, rawLookup_2, raw_steps_0.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_3, false, _, rawLookup_3, raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_4, false, _, rawLookup_4, raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_5, false, _, rawLookup_5, raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, .inl rfl, by decide +kernel⟩, ⟨⟨raw_6, false, _, rawLookup_6, raw_steps_1.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_7, false, _, rawLookup_7, raw_steps_1.2.2.2.2.2, .inl rfl, by decide +kernel⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩)
    (closed_of_calls ⟨⟨source_0, false, _, lookup_absDiff, raw_steps_0.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_1, false, _, lookup_clampAdd, raw_steps_0.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_2, false, _, lookup_classify, raw_steps_0.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_3, false, _, lookup_scale, raw_steps_0.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_4, false, _, lookup_sum, raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_5, false, _, lookup_tardiness, raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_6, false, _, lookup_totalWeightedTardiness, raw_steps_1.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_7, false, _, lookup_weightedTardiness, raw_steps_1.2.2.2.1, .inl rfl, by decide +kernel⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩)
    (fun _ h => .inl h) hn args

theorem rawClosedTable : Closed program table (table ++ []) = true :=
  closed_of_calls ⟨⟨source_0, false, _, lookup_absDiff, raw_steps_0.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_1, false, _, lookup_clampAdd, raw_steps_0.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_2, false, _, lookup_classify, raw_steps_0.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_3, false, _, lookup_scale, raw_steps_0.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_5, false, _, lookup_tardiness, raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_7, false, _, lookup_weightedTardiness, raw_steps_1.2.2.2.1, .inl rfl, by decide +kernel⟩, trivial⟩⟩⟩⟩⟩⟩

/-- `basic.absDiff`, as exported. -/
theorem absDiff_raw (p0 : BitVec 32) (p1 : BitVec 32) (m : Zig.Mem) :
    (run rawProgram "basic.absDiff" [(Value.int true 32 p0), (Value.int true 32 p1)]).run m =
      (fun v => ((Value.int false 32 v), m)) <$> Basic.absDiff p0 p1 := by
  have h : (run program "basic.absDiff" [(Value.int true 32 p0), (Value.int true 32 p1)]).run m =
      (fun v => ((Value.int false 32 v), m)) <$> Basic.absDiff p0 p1 := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact absDiff_run p0 p1 m
  rw [raw_run_eq (n := "basic.absDiff") (by decide) [(Value.int true 32 p0), (Value.int true 32 p1)]]
  exact h

/-- `basic.clampAdd`, as exported. -/
theorem clampAdd_raw (p0 : BitVec 16) (p1 : BitVec 16) (m : Zig.Mem) :
    (run rawProgram "basic.clampAdd" [(Value.int false 16 p0), (Value.int false 16 p1)]).run m =
      (fun v => ((Value.int false 16 v), m)) <$> Basic.clampAdd p0 p1 := by
  have h : (run program "basic.clampAdd" [(Value.int false 16 p0), (Value.int false 16 p1)]).run m =
      (fun v => ((Value.int false 16 v), m)) <$> Basic.clampAdd p0 p1 := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact clampAdd_run p0 p1 m
  rw [raw_run_eq (n := "basic.clampAdd") (by decide) [(Value.int false 16 p0), (Value.int false 16 p1)]]
  exact h

/-- `basic.classify`, as exported. -/
theorem classify_raw (p0 : BitVec 8) (m : Zig.Mem) :
    (run rawProgram "basic.classify" [(Value.int false 8 p0)]).run m =
      (fun v => ((Value.int false 8 v), m)) <$> Basic.classify p0 := by
  have h : (run program "basic.classify" [(Value.int false 8 p0)]).run m =
      (fun v => ((Value.int false 8 v), m)) <$> Basic.classify p0 := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact classify_run p0 m
  rw [raw_run_eq (n := "basic.classify") (by decide) [(Value.int false 8 p0)]]
  exact h

/-- `basic.scale`, as exported. -/
theorem scale_raw (p0 : BitVec 32) (p1 : BitVec 8) (m : Zig.Mem) :
    (run rawProgram "basic.scale" [(Value.int false 32 p0), (Value.int false 8 p1)]).run m =
      (fun v => ((Value.int false 32 v), m)) <$> Basic.scale p0 p1 := by
  have h : (run program "basic.scale" [(Value.int false 32 p0), (Value.int false 8 p1)]).run m =
      (fun v => ((Value.int false 32 v), m)) <$> Basic.scale p0 p1 := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact scale_run p0 p1 m
  rw [raw_run_eq (n := "basic.scale") (by decide) [(Value.int false 32 p0), (Value.int false 8 p1)]]
  exact h

/-- `basic.sum`, as exported. -/
theorem sum_raw (p0 : Zig.Slice) (m : Zig.Mem) (hwf : m.ClockWf)
    (a0 : Array (BitVec 32)) (m0 : Zig.Mem)
    (r0 : ((Zig.readSlice (BitVec 32) 4 p0).run m).run = some (.ok (a0, m0))) :
    RelR (fun p q => p.1 = q.1 ∧ UpToReads m p.2 ∧ q.2 = m)
      ((run rawProgram "basic.sum" [Value.slice p0]).run m)
      ((fun v => ((Value.int false 64 v), m)) <$> Basic.sum a0) := by
  have h : RelR (fun p q => p.1 = q.1 ∧ UpToReads m p.2 ∧ q.2 = m)
      ((run program "basic.sum" [Value.slice p0]).run m)
      ((fun v => ((Value.int false 64 v), m)) <$> Basic.sum a0) := by
    rw [run_of_lookup (show program.lookup "basic.sum" = some source_4 from lookup_sum)]
    exact sum_step (run program) p0 m hwf a0 m0 r0
  rw [raw_run_eq (n := "basic.sum") (by decide) [Value.slice p0]]
  exact h

/-- `basic.tardiness`, as exported. -/
theorem tardiness_raw (p0 : BitVec 32) (p1 : BitVec 32) (m : Zig.Mem) :
    (run rawProgram "basic.tardiness" [(Value.int false 32 p0), (Value.int false 32 p1)]).run m =
      (fun v => ((Value.int false 32 v), m)) <$> Basic.tardiness p0 p1 := by
  have h : (run program "basic.tardiness" [(Value.int false 32 p0), (Value.int false 32 p1)]).run m =
      (fun v => ((Value.int false 32 v), m)) <$> Basic.tardiness p0 p1 := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact tardiness_run p0 p1 m
  rw [raw_run_eq (n := "basic.tardiness") (by decide) [(Value.int false 32 p0), (Value.int false 32 p1)]]
  exact h

/-- `basic.totalWeightedTardiness`, as exported. -/
theorem totalWeightedTardiness_raw (p0 : Zig.Slice) (m : Zig.Mem) (hwf : m.ClockWf)
    (a0 : Array (struct_basic'Job)) (m0 : Zig.Mem)
    (r0 : ((Zig.readSlice (struct_basic'Job) 4 p0).run m).run = some (.ok (a0, m0))) :
    RelR (fun p q => p.1 = q.1 ∧ UpToReads m p.2 ∧ q.2 = m)
      ((run rawProgram "basic.totalWeightedTardiness" [Value.slice p0]).run m)
      ((fun v => ((Value.int false 64 v), m)) <$> Basic.totalWeightedTardiness a0) := by
  have h : RelR (fun p q => p.1 = q.1 ∧ UpToReads m p.2 ∧ q.2 = m)
      ((run program "basic.totalWeightedTardiness" [Value.slice p0]).run m)
      ((fun v => ((Value.int false 64 v), m)) <$> Basic.totalWeightedTardiness a0) := by
    exact totalWeightedTardiness_run p0 m hwf a0 m0 r0
  rw [raw_run_eq (n := "basic.totalWeightedTardiness") (by decide) [Value.slice p0]]
  exact h

/-- `basic.weightedTardiness`, as exported. -/
theorem weightedTardiness_raw (p0 : struct_basic'Job) (p1 : BitVec 32) (m : Zig.Mem) :
    (run rawProgram "basic.weightedTardiness" [(struct_basic'Job.enc p0), (Value.int false 32 p1)]).run m =
      (fun v => ((Value.int false 32 v), m)) <$> Basic.weightedTardiness p0 p1 := by
  have h : (run program "basic.weightedTardiness" [(struct_basic'Job.enc p0), (Value.int false 32 p1)]).run m =
      (fun v => ((Value.int false 32 v), m)) <$> Basic.weightedTardiness p0 p1 := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact weightedTardiness_eq p0 p1 m
  rw [raw_run_eq (n := "basic.weightedTardiness") (by decide) [(struct_basic'Job.enc p0), (Value.int false 32 p1)]]
  exact h

end Basic.AirCert
