-- air2lean AIR semantics certificate (docs/air-semantics.md). Generated; do not edit.
import Air2Lean.SemView
import Air2Lean.SemLocals
import Air2Lean.CertEquations
import Air2Lean.PolicyTable
import Air2Lean.CertCallees
import Air2Lean.CertAnswers
import Proofs.Errors.Gen

set_option linter.unusedSimpArgs false

noncomputable section

namespace Errors.AirCert

open Air2Lean Air2Lean.Sem

/-! Certified: `errors.digitOrZero`, `errors.parseDigit`, `errors.sumDigits`

Outside the certificate fragment:

(none)

The Canon rewrites that fired on each function (`Raw.canonicalizeTraced`); a certificate
is over the canonical AIR, so they are trusted (docs/air-semantics.md §Canonicalization), but not
by a theorem about an exported function (`_raw`).
A rewrite is not listed where its actual input and output are natively bound (TRU-02) to a
generic theorem (`CanonCertificate.bound`, whose theorems docs/air-semantics.md
§Canonicalization lists); that binding is per function, and the program-level renaming
stays trusted:

* `errors.digitOrZero` trusted-Canon: none
* `errors.parseDigit` trusted-Canon: none
* `errors.sumDigits` trusted-Canon: none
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
"errors.digitOrZero"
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"errors.parseDigit"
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
(nat_lit 0)
(@_root_.instOfNatNat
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.Air2Lean.Op.isNonErr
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.errPayload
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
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
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.Air2Lean.Op.errCode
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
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
@_root_.Air2Lean.Inst))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))))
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
(@_root_.Air2Lean.Ty.errorUnion
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn (u8) error{NotDigit}!u8")
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.bool
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.noreturn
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
"NotDigit"
(@_root_.List.nil
@_root_.String)))))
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))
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
"errors.digitOrZero"
(@_root_.Option.some
@_root_.String
"root")
"errors.digitOrZero"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"errors.parseDigit"
(@_root_.Option.some
@_root_.String
"root")
"errors.parseDigit"
(@_root_.Option.none
@_root_.String))
(@_root_.List.nil
@_root_.Air2Lean.Identity.Record))))
(@_root_.List.toArray
@_root_.Air2Lean.ExternDecl
(@_root_.List.nil
@_root_.Air2Lean.ExternDecl))
(@_root_.Option.some
@_root_.Air2Lean.ExportDecl
(@_root_.Air2Lean.ExportDecl.mk
"digitOrZero"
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
"errors.parseDigit"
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 48)
(@_root_.instOfNat
(nat_lit 48))))))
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.Air2Lean.Val.bool
@_root_.Bool.true)))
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
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 57)
(@_root_.instOfNat
(nat_lit 57))))))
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))))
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
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.errUnionErr
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
"NotDigit")))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
@_root_.Air2Lean.Inst)))))))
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
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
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
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 48)
(@_root_.instOfNat
(nat_lit 48))))))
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
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.wrapErrPayload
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))))))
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
(@_root_.Air2Lean.Ty.errorUnion
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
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
@_root_.Air2Lean.Ty.bool
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.noreturn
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
"NotDigit"
(@_root_.List.nil
@_root_.String)))))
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
"errors.parseDigit"
(@_root_.Option.some
@_root_.String
"root")
"errors.parseDigit"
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
"errors.sumDigits"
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
(nat_lit 33)
(@_root_.instOfNatNat
(nat_lit 33)))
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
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
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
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
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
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
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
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
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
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
"c")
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"errors.parseDigit"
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
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))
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
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13)))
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19))))))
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))))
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
(nat_lit 22)
(@_root_.instOfNatNat
(nat_lit 22))))))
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
(nat_lit 41)
(@_root_.instOfNatNat
(nat_lit 41)))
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
(nat_lit 24)
(@_root_.instOfNatNat
(nat_lit 24)))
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
@_root_.Air2Lean.Inst))))))))))))))))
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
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
(nat_lit 26)
(@_root_.instOfNatNat
(nat_lit 26)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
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
(nat_lit 27)
(@_root_.instOfNatNat
(nat_lit 27)))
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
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
(nat_lit 29)
(@_root_.instOfNatNat
(nat_lit 29)))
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
(nat_lit 30)
(@_root_.instOfNatNat
(nat_lit 30)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.wrapErrPayload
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
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 30)
(@_root_.instOfNatNat
(nat_lit 30))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))))))))))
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
(@_root_.Air2Lean.Ty.errorUnion
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13)))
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
(@_root_.Air2Lean.Ty.int
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8))))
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
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn (u8) error{NotDigit}!u8")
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
"NotDigit"
(@_root_.List.nil
@_root_.String)))))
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
"errors.sumDigits"
(@_root_.Option.some
@_root_.String
"root")
"errors.sumDigits"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"errors.parseDigit"
(@_root_.Option.some
@_root_.String
"root")
"errors.parseDigit"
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
def program : _root_.Air2Lean.Program := { funcs := #[source_0, source_1, source_2], models := (@_root_.List.toArray
@_root_.Air2Lean.ModelBinding
(@_root_.List.nil
@_root_.Air2Lean.ModelBinding)) }

/-- The program has no registry model (`Sem.Models`). -/
instance : Models program := .empty rfl

/-- A number for each name that the step policies of `program` read (`Eval.nameCode`). -/
def policies_codes : List Nat :=
  [164120163445062998966642459300918806420, 42525553607685557807558867328533443365352, 10466916835166939378847292117907156876061519]

theorem policies_row_0 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_0
    ⟨2, false, false, false, false, [1], [], [1]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_1 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_1
    ⟨1, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_2 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_2
    ⟨0, false, false, false, false, [1], [], [1]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

/-- The rows of the functions of `program`. -/
def policies_rows : List _root_.Air2Lean.Eval.Fn :=
  [⟨2, false, false, false, false, [1], [], [1]⟩,
    ⟨1, false, false, false, false, [], [], []⟩,
    ⟨0, false, false, false, false, [1], [], [1]⟩]

theorem policies_table : _root_.Air2Lean.Eval.policies policies_codes.length policies_rows [] [] =
    [⟨false, false, false⟩,
      ⟨false, false, false⟩,
      ⟨false, false, false⟩] :=
  _root_.Air2Lean.Eval.policies_of (by decide +kernel)

theorem policies_order : _root_.Air2Lean.Eval.increasing policies_codes = true := by decide +kernel

theorem policies_all : _root_.Air2Lean.Eval.Rows policies_codes (_root_.Air2Lean.Eval.refs program.funcs) program.funcs.toList policies_rows :=
  ⟨policies_row_0, policies_row_1, policies_row_2, trivial⟩

theorem policies_names : (program.funcs.toList.map (·.name)).Nodup :=
  _root_.Air2Lean.Eval.names_nodup policies_order policies_all (by decide +kernel)

theorem policies : program.tickPolicies =
    #[("errors.digitOrZero", { loop := false, entry := false, frame := false }),
      ("errors.parseDigit", { loop := false, entry := false, frame := false }),
      ("errors.sumDigits", { loop := false, entry := false, frame := false })] :=
  _root_.Air2Lean.Eval.tickPolicies_of policies_order rfl policies_all
    (by decide +kernel) (by decide +kernel) rfl policies_table

/-- The decoded canonical AIR of `errors.digitOrZero` in the original program. -/
def air_digitOrZero : _root_.Air2Lean.Func := source_0

theorem lookup_digitOrZero : program.lookup "errors.digitOrZero" = some air_digitOrZero :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 0 rfl rfl
theorem tick_digitOrZero : program.tickPolicy "errors.digitOrZero" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 0 rfl
theorem policy_digitOrZero : program.ticked "errors.digitOrZero" = false := congrArg _root_.Air2Lean.TickPolicy.loop tick_digitOrZero
theorem entry_digitOrZero : program.entryTicked "errors.digitOrZero" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_digitOrZero
theorem frame_digitOrZero : program.framed "errors.digitOrZero" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_digitOrZero

/-- The decoded canonical AIR of `errors.parseDigit` in the original program. -/
def air_parseDigit : _root_.Air2Lean.Func := source_1

theorem lookup_parseDigit : program.lookup "errors.parseDigit" = some air_parseDigit :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 1 rfl rfl
theorem tick_parseDigit : program.tickPolicy "errors.parseDigit" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 1 rfl
theorem policy_parseDigit : program.ticked "errors.parseDigit" = false := congrArg _root_.Air2Lean.TickPolicy.loop tick_parseDigit
theorem entry_parseDigit : program.entryTicked "errors.parseDigit" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_parseDigit
theorem frame_parseDigit : program.framed "errors.parseDigit" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_parseDigit

/-- The decoded canonical AIR of `errors.sumDigits` in the original program. -/
def air_sumDigits : _root_.Air2Lean.Func := source_2

theorem lookup_sumDigits : program.lookup "errors.sumDigits" = some air_sumDigits :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 2 rfl rfl
theorem tick_sumDigits : program.tickPolicy "errors.sumDigits" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 2 rfl
theorem policy_sumDigits : program.ticked "errors.sumDigits" = false := congrArg _root_.Air2Lean.TickPolicy.loop tick_sumDigits
theorem entry_sumDigits : program.entryTicked "errors.sumDigits" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_sumDigits
theorem frame_sumDigits : program.framed "errors.sumDigits" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_sumDigits

theorem air_digitOrZero_slots : slotsOf air_digitOrZero = [] := slotsOf_flat 3 (by decide +kernel)
attribute [local air_sem ↓] air_digitOrZero_slots

theorem air_parseDigit_slots : slotsOf air_parseDigit = [] := slotsOf_flat 4 (by decide +kernel)
attribute [local air_sem ↓] air_parseDigit_slots

theorem air_sumDigits_name : air_sumDigits.name = "errors.sumDigits" := rfl
theorem air_sumDigits_dialect : air_sumDigits.dialect = { version := Air2Lean.ZigVersion.v0_15_2, arch := "x86_64", os := "linux", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["64bit", "cmov", "cx8", "fxsr", "idivq_to_divl", "macrofusion", "mmx", "nopl", "slow_3ops_lea", "slow_incdec", "sse", "sse2", "vzeroupper", "x87"], linkLibc := (some false), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_sumDigits_body : air_sumDigits.body =
  #[⟨0, 0, (.arg 0)⟩,
    ⟨32, 2, (.line 2)⟩,
    ⟨1, 3, .alloc⟩,
    ⟨2, 2, (.store (.inst 1) (.int 4 (0 : Int)))⟩,
    ⟨33, 2, (.dbg (some "total") (some (.inst 1)))⟩,
    ⟨3, 5, .alloc⟩,
    ⟨4, 2, (.store (.inst 3) (.int 6 (0 : Int)))⟩,
    ⟨34, 2, (.line 3)⟩,
    ⟨5, 6, (.sliceLen (.inst 0))⟩,
    ⟨6, 2, (.block #[⟨7, 7, (.loop #[⟨8, 6, (.load (.inst 3))⟩,
    ⟨9, 2, (.block #[⟨10, 8, (.bitcast false (.inst 8))⟩,
    ⟨11, 8, (.bitcast false (.inst 5))⟩,
    ⟨12, 9, (.cmp .lt (.inst 10) (.inst 11))⟩,
    ⟨13, 7, (.condBr (.inst 12) #[⟨14, 10, (.sliceElemVal (.inst 0) (.inst 8))⟩,
    ⟨35, 2, (.dbg (some "c") (some (.inst 14)))⟩,
    ⟨36, 2, (.line 4)⟩,
    ⟨15, 4, (.load (.inst 1))⟩,
    ⟨37, 2, (.line 4)⟩,
    ⟨16, 11, (.call (.func "errors.parseDigit" false none) #[(.inst 14)])⟩,
    ⟨17, 10, (.try (.inst 16) #[⟨18, 13, (.errCode (.inst 16))⟩,
    ⟨38, 2, (.line 4)⟩,
    ⟨19, 1, (.wrapErr (.inst 18))⟩,
    ⟨20, 7, (.ret (.inst 19))⟩])⟩,
    ⟨21, 4, (.intCast false (.inst 17))⟩,
    ⟨39, 2, (.line 4)⟩,
    ⟨22, 4, (.arith .add .checked (.inst 15) (.inst 21))⟩,
    ⟨23, 2, (.store (.inst 1) (.inst 22))⟩,
    ⟨40, 2, (.line 5)⟩,
    ⟨41, 2, (.dbg none none)⟩,
    ⟨24, 7, (.br 9 .void)⟩] #[⟨25, 7, (.br 6 .void)⟩])⟩])⟩,
    ⟨26, 6, (.arith .add .unchecked (.inst 8) (.int 6 (1 : Int)))⟩,
    ⟨27, 2, (.store (.inst 3) (.inst 26))⟩,
    ⟨28, 7, (.repeat 7)⟩])⟩])⟩,
    ⟨42, 2, (.line 6)⟩,
    ⟨29, 4, (.load (.inst 1))⟩,
    ⟨43, 2, (.line 6)⟩,
    ⟨30, 1, (.wrapErrPayload (.inst 29))⟩,
    ⟨31, 7, (.ret (.inst 30))⟩] := rfl
theorem air_sumDigits_types : air_sumDigits.types = #[(.ptr "slice" true 10), (.errorUnion 13 4), .void, (.ptr "one" false 4), (.int false 32), (.ptr "one" false 6), (.int false 64), .noreturn, (.int false 64), .bool, (.int false 8), (.errorUnion 13 10), (.other "fn (u8) error{NotDigit}!u8"), (.errorSet (some #["NotDigit"]))] := rfl
theorem air_sumDigits_layouts : air_sumDigits.layouts = #[{ size := (some 16), align := (some 8), offsets := #[], ptrAlign := (some 1), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 2), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 2), align := (some 2), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_sumDigits_params : air_sumDigits.params = #[0] := rfl
theorem air_sumDigits_abiCalls : air_sumDigits.abiCalls = #[] := (rfl)
theorem air_sumDigits_ioModel : air_sumDigits.ioModel = .std := rfl
attribute [local air_sem] air_sumDigits_name air_sumDigits_dialect air_sumDigits_body air_sumDigits_types air_sumDigits_layouts air_sumDigits_params air_sumDigits_abiCalls air_sumDigits_ioModel


theorem air_sumDigits_slots : slotsOf air_sumDigits = [] := slotsOf_flat 6 (by decide +kernel)
theorem air_sumDigits_reg1 : regAlloc air_sumDigits 1 3 = true := regAlloc_flat 6 (by decide +kernel)
theorem air_sumDigits_reg3 : regAlloc air_sumDigits 3 5 = true := regAlloc_flat 6 (by decide +kernel)
attribute [local air_sem ↓] air_sumDigits_slots air_sumDigits_reg1 air_sumDigits_reg3
attribute [local air_sem] air_sumDigits_reg1 air_sumDigits_reg3

theorem plain_0 : plain .std ["errors.parseDigit"] = true := by decide +kernel
theorem callee_0 : panicOf? "errors.parseDigit" = none := (plain_at plain_0 0 rfl).1
theorem bound_0 : boundStdFn? "errors.parseDigit" .std = none := (plain_at plain_0 0 rfl).2

/-- The certified functions, by fully qualified name. -/
def table : Table := [
  "errors.digitOrZero",
  "errors.parseDigit"]

def genArms : List (String × (List Value → Zig.MemM Value)) := [
  ("errors.digitOrZero", fun args =>
    StateT.lift ((fun v => (Value.int false 8 v)) <$> Errors.digitOrZero ((args.getD 0 .void).toBV 8))),
  ("errors.parseDigit", fun args =>
    StateT.lift ((fun v => (Value.ofExcept (fun x => (Value.int false 8 x)) v)) <$> Errors.parseDigit ((args.getD 0 .void).toBV 8)))]

theorem gen_names : (genArms.map (·.1)).Nodup :=
  names_of (names := ["errors.digitOrZero", "errors.parseDigit"]) rfl (by decide +kernel)

/-- The generated definitions as a call oracle (arguments decoded by type). -/
def gen : Oracle := answer (fun _ _ => StateT.lift stuck) genArms

@[local air_sem] theorem gen_at_0 (args : List Value) : gen "errors.digitOrZero" args =
    StateT.lift ((fun v => (Value.int false 8 v)) <$> Errors.digitOrZero ((args.getD 0 .void).toBV 8)) :=
  answer_at gen_names 0 rfl args
@[local air_sem] theorem gen_at_1 (args : List Value) : gen "errors.parseDigit" args =
    StateT.lift ((fun v => (Value.ofExcept (fun x => (Value.int false 8 x)) v)) <$> Errors.parseDigit ((args.getD 0 .void).toBV 8)) :=
  answer_at gen_names 1 rfl args

set_option maxHeartbeats 400000 in
/-- `errors.digitOrZero`: the AIR semantics of the decoded function, with the generated program answering its calls, equals the generated definition. -/
theorem digitOrZero_step (p0 : BitVec 8) (m : Zig.Mem) :
    (execFunc program gen air_digitOrZero [(Value.int false 8 p0)]).run m =
      (fun v => ((Value.int false 8 v), m)) <$> Errors.digitOrZero p0 := by
  conv => rhs; rw [Errors.digitOrZero]
  simp (maxSteps := 2000000) only [air_digitOrZero, air_sem, policy_digitOrZero, entry_digitOrZero, frame_digitOrZero, source_0, callee_0, bound_0]

theorem digitOrZero_fix (args : List Value)
    (h : argsOk air_digitOrZero air_digitOrZero.params.toList args = true) :
    execFunc program gen air_digitOrZero args = gen "errors.digitOrZero" args := by
  replace h : argsOk air_digitOrZero [0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOk (.int false 8) v0 = true := h0
  rw [valOk_int h0]
  refine StateT.ext fun m => ?_
  rw [digitOrZero_step (v0.toBV 8)]
  simp only [air_sem]

set_option maxHeartbeats 800000 in
/-- `errors.parseDigit`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem parseDigit_step (call : Oracle) (p0 : BitVec 8) (m : Zig.Mem) :
    (execFunc program call air_parseDigit [(Value.int false 8 p0)]).run m =
      (fun v => ((Value.ofExcept (fun x => (Value.int false 8 x)) v), m)) <$> Errors.parseDigit p0 := by
  conv => rhs; rw [Errors.parseDigit]
  simp (maxSteps := 2000000) only [air_parseDigit, air_sem, policy_parseDigit, entry_parseDigit, frame_parseDigit, source_1]

theorem parseDigit_fix (args : List Value)
    (h : argsOk air_parseDigit air_parseDigit.params.toList args = true) :
    execFunc program gen air_parseDigit args = gen "errors.parseDigit" args := by
  replace h : argsOk air_parseDigit [0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOk (.int false 8) v0 = true := h0
  rw [valOk_int h0]
  refine StateT.ext fun m => ?_
  rw [parseDigit_step gen (v0.toBV 8)]
  simp only [air_sem]

/-- The generated program satisfies every certified function's AIR equation. -/
theorem gen_fixpoint : Fixpoint program gen table :=
  ⟨(by intro f args hp ha; rw [lookup_digitOrZero] at hp; cases hp; exact digitOrZero_fix args ha), (by intro f args hp ha; rw [lookup_parseDigit] at hp; cases hp; exact parseDigit_fix args ha), trivial⟩

/-- The AIR semantics restricted to the certified names, using the complete original
program's lookup and cost policy, is below the
generated program: every terminating AIR behaviour is the generated definition's. -/
theorem run_le_gen : Lean.Order.PartialOrder.rel (runOn program table) gen :=
  run_le_of_table gen_fixpoint

/-- `errors.parseDigit` makes no certified call: its AIR semantics equals the generated definition. -/
theorem parseDigit_run (p0 : BitVec 8) (m : Zig.Mem) :
    (runOn program table "errors.parseDigit" [(Value.int false 8 p0)]).run m =
      (fun v => ((Value.ofExcept (fun x => (Value.int false 8 x)) v), m)) <$> Errors.parseDigit p0 := by
  rw [runOn_of_lookup (by decide) lookup_parseDigit]
  exact parseDigit_step _ p0 m

theorem parseDigit_complete (p0 : BitVec 8) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun v => ((Value.ofExcept (fun x => (Value.int false 8 x)) v), m)) <$> Errors.parseDigit p0)
      ((runOn program table "errors.parseDigit" [(Value.int false 8 p0)]).run m) :=
  rel_of_eq (parseDigit_run p0 m).symm

/-- `errors.digitOrZero`: every terminating AIR run is the generated definition's. -/
theorem digitOrZero_sound (p0 : BitVec 8) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((runOn program table "errors.digitOrZero" [(Value.int false 8 p0)]).run m)
      ((fun v => ((Value.int false 8 v), m)) <$> Errors.digitOrZero p0) := by
  have h : Lean.Order.PartialOrder.rel ((runOn program table "errors.digitOrZero" [(Value.int false 8 p0)]).run m)
      ((gen "errors.digitOrZero" [(Value.int false 8 p0)]).run m) := run_le_gen "errors.digitOrZero" [(Value.int false 8 p0)] m
  simp only [air_sem] at h
  exact h

/-- `errors.digitOrZero`: the generated definition terminates only as the AIR does: it is below `run`. -/
theorem digitOrZero_complete (p0 : BitVec 8) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun v => ((Value.int false 8 v), m)) <$> Errors.digitOrZero p0)
      ((runOn program table "errors.digitOrZero" [(Value.int false 8 p0)]).run m) := by
  have h_complete : (fun g => ∀ (a0 : BitVec 8) (m : Zig.Mem), True → Lean.Order.PartialOrder.rel ((fun v => ((Value.int false 8 v), m)) <$> g a0) ((runOn program table "errors.digitOrZero" [(Value.int false 8 a0)]).run m)) ((fun (v0 : BitVec 8) => Errors.digitOrZero v0)) := by
    intro a0 m hfixed
    conv => lhs; delta Errors.digitOrZero
    rw [runOn_of_lookup (by decide) lookup_digitOrZero]
    simp (config := { failIfUnchanged := false }) only [air_sem, id_map', air_digitOrZero, policy_digitOrZero, entry_digitOrZero, frame_digitOrZero, source_0, callee_0, bound_0, Env.val, Frame.cell]
    all_goals repeat (first
      | with_reducible exact Lean.Order.PartialOrder.rel_refl
      | exact parseDigit_complete _ _
      | (refine Lean.Order.PartialOrder.rel_trans ?_ (Lean.Order.MonoBind.bind_mono_left (parseDigit_complete _ _))
         simp only [bind_map_left]
         first
         | refine bind_le_ok _ (fun _ => True) (fun _ _ => True.intro) ?_
         | (conv => lhs; rw [← bind_pure_comp]
            refine bind_le_ok _ (fun _ => True) (fun _ _ => True.intro) ?_)
         rintro r _
         cases r <;> simp (config := { failIfUnchanged := false }) only [air_sem, id_map', air_digitOrZero, policy_digitOrZero, entry_digitOrZero, frame_digitOrZero, source_0, callee_0, bound_0, Env.val, Frame.cell])
      | (with_reducible refine map_bind_le_ok _ _ Lean.Order.PartialOrder.rel_refl (fun _ => True) (fun _ _ => True.intro) ?_
         intro r _; simp (config := { failIfUnchanged := false }) only [air_sem, id_map', air_digitOrZero, policy_digitOrZero, entry_digitOrZero, frame_digitOrZero, source_0, callee_0, bound_0, Env.val, Frame.cell])
      | (split <;> simp (config := { failIfUnchanged := false }) only [air_sem, id_map', air_digitOrZero, policy_digitOrZero, entry_digitOrZero, frame_digitOrZero, source_0, callee_0, bound_0, Env.val, Frame.cell, *])
      | (with_reducible apply Lean.Order.MonoBind.bind_mono_right; intro)
      | (simp only [map_bind]; with_reducible apply Lean.Order.MonoBind.bind_mono_right; intro)
      | exact Lean.Order.PartialOrder.rel_refl
      | (apply Lean.Order.MonoBind.bind_mono_right; intro))
  exact h_complete p0 m (by simp)

/-- `errors.digitOrZero`: its AIR semantics equals the generated definition. -/
theorem digitOrZero_eq (p0 : BitVec 8) (m : Zig.Mem) :
    (runOn program table "errors.digitOrZero" [(Value.int false 8 p0)]).run m =
      (fun v => ((Value.int false 8 v), m)) <$> Errors.digitOrZero p0 :=
  Lean.Order.PartialOrder.rel_antisymm (digitOrZero_sound p0 m) (digitOrZero_complete p0 m)

def typed_parseDigit (args : List Value) : Bool := argsOk air_parseDigit air_parseDigit.params.toList args
theorem typed_parseDigit_ok (p0 : BitVec 8) : typed_parseDigit [(Value.int false 8 p0)] = true := rfl

def typed_sumDigits (args : List Value) : Bool := argsOk air_sumDigits air_sumDigits.params.toList args
theorem typed_sumDigits_ok (p0 : Zig.Slice) : typed_sumDigits [(Value.slice p0)] = true := rfl

/-- The caller of a function read each of its slices (`Zig.readSlice`) from `m₀`. -/
def viewReady (m₀ : Zig.Mem) : String → List Value → Prop
  | "errors.parseDigit", _ => True
  | "errors.sumDigits", args =>
    (∀ s, args[0]? = some (Value.slice s) → ∃ a, readAt m₀ (Zig.readSlice (BitVec 8) 1 s) = pure a)
  | _, _ => True

/-- The generated definitions as the answers to a view's calls, from the memory `m₀` of the
outermost call: each gets the items that `Zig.readSlice` reads there (`readAt`). -/
def viewGen (m₀ : Zig.Mem) : Oracle
  | "errors.parseDigit", args =>
    if typed_parseDigit args then StateT.lift (do
      (fun v => (Value.ofExcept (fun x => (Value.int false 8 x)) v)) <$> Errors.parseDigit ((args.getD 0 .void).toBV 8))
    else StateT.lift stuck
  | "errors.sumDigits", args =>
    if typed_sumDigits args then StateT.lift (do
      let a0 ← readAt m₀ (Zig.readSlice (BitVec 8) 1 ((args.getD 0 .void).toSlice))
      (fun v => (Value.ofExcept (fun x => (Value.int false 32 x)) v)) <$> Errors.sumDigits a0)
    else StateT.lift stuck
  | _, _ => StateT.lift stuck

theorem viewGen_parseDigit (m₀ : Zig.Mem) (p0 : BitVec 8) (m : Zig.Mem) :
    (viewGen m₀ "errors.parseDigit" [(Value.int false 8 p0)]).run m = (fun v => ((Value.ofExcept (fun x => (Value.int false 8 x)) v), m)) <$> Errors.parseDigit p0 := by
  simp only [viewGen, typed_parseDigit_ok, air_sem]

theorem viewGen_sumDigits (m₀ : Zig.Mem) (p0 : Zig.Slice) (a0 : Array (BitVec 8)) (r0 : readAt m₀ (Zig.readSlice (BitVec 8) 1 p0) = pure a0) (m : Zig.Mem) :
    (viewGen m₀ "errors.sumDigits" [Value.slice p0]).run m = (fun v => ((Value.ofExcept (fun x => (Value.int false 32 x)) v), m)) <$> Errors.sumDigits a0 := by
  simp only [viewGen, typed_sumDigits_ok, r0, air_sem]

/-- The certified functions of `table` call only each other. -/
theorem closed : (table.all fun n => (program.lookup n).all fun f =>
    Walk.everyBody (callsIn (program.fnTargets f) table) f.body.toList) = true := by
  simp only [table, List.all_cons, List.all_nil, Option.all_some, Walk.everyBody, Walk.everyInst, Walk.everyCases, callsIn, air_sem, lookup_digitOrZero, air_digitOrZero, source_0, callee_0, bound_0, lookup_parseDigit, air_parseDigit, source_1]

theorem parseDigit_answer : ∀ (m₀ : Zig.Mem) (args : List Value) (m : Zig.Mem), m₀.ClockWf →
      viewReady m₀ "errors.parseDigit" args → UpToReads m₀ m →
      RelLe false (fun p q => p.1 = q.1 ∧ p.1.noPtr = true ∧ UpToReads m₀ p.2 ∧ q.2 = m₀)
        ((run program "errors.parseDigit" args).run m) ((viewGen m₀ "errors.parseDigit" args).run m₀) := by
  intro m₀ args m _
  by_cases h : typed_parseDigit args = true
  ·
    replace h : argsOk air_parseDigit [0] args = true := h
    obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
    obtain rfl := argsOk_nil h
    replace h0 : valOk (.int false 8) v0 = true := h0
    rw [valOk_int h0]
    intro _ hm
    generalize (v0.toBV 8) = p0
    rw [viewGen_parseDigit m₀ p0, ← runOn_eq_run closed (by decide)]
    exact relLe_answer _ (.of_eq (parseDigit_run p0 m)) (by intro v; first | rfl | (cases v <;> rfl)) hm
  · intro _ _
    simp only [viewGen, h, Bool.false_eq_true, ite_false]
    rw [run_of_lookup lookup_parseDigit, execFunc]
    split
    · exact absurd ‹_› h
    · exact .inr relR_stuck

/-- The items of `errors.sumDigits`'s slice parameters, by their `arg` instruction. -/
def view_sumDigits (a0 : Array (BitVec 8)) : InstId → Option (Array Value) :=
  fun k => if k = 0 then some (a0.map (fun x => (Value.int false 8 x))) else none

/-- The item type of each viewed slice. -/
def viewTy_sumDigits : InstId → TyId :=
  fun k => if k = 0 then 10 else 0


/-- The generated exits of `errors.sumDigits` as AIR exits. -/
def enc_sumDigits : Errors.sumDigitsExit → Exit
  | .ret v => .ret (Value.ofExcept (fun x => (Value.int false 32 x)) v)
  | .br9 => .br 9 .void
  | .br6 => .br 6 .void
  | .rep7 => .rep 7

set_option maxHeartbeats 600000 in
theorem sumDigits_loop7_body (m₀ : Zig.Mem) (a0 : Array (BitVec 8)) (p0 : Zig.Slice) (hs0 : a0.size = p0.len.toNat) (r0 : readAt m₀ (Zig.readSlice (BitVec 8) 1 p0) = pure a0) (args : List Value) (slots : List (InstId × Zig.Ptr)) (env : Env) (st : Frame) (x5 : BitVec 64)
    (h0 : env 0 = some (0, (Value.slice p0))) (h5 : env 5 = some (6, (Value.int false 64 x5))) (h1 : env 1 = some (3, .cell 1 3 [])) (h3 : env 3 = some (5, .cell 3 5 [])) (s : Errors.sumDigitsLocals) (m : Zig.Mem) :
    ((execIteration ⟨program, air_sumDigits, args, (viewGen m₀), (view_sumDigits a0), slots⟩ (Array.toList #[⟨8, 6, (.load (.inst 3))⟩,
    ⟨9, 2, (.block #[⟨10, 8, (.bitcast false (.inst 8))⟩,
    ⟨11, 8, (.bitcast false (.inst 5))⟩,
    ⟨12, 9, (.cmp .lt (.inst 10) (.inst 11))⟩,
    ⟨13, 7, (.condBr (.inst 12) #[⟨14, 10, (.sliceElemVal (.inst 0) (.inst 8))⟩,
    ⟨35, 2, (.dbg (some "c") (some (.inst 14)))⟩,
    ⟨36, 2, (.line 4)⟩,
    ⟨15, 4, (.load (.inst 1))⟩,
    ⟨37, 2, (.line 4)⟩,
    ⟨16, 11, (.call (.func "errors.parseDigit" false none) #[(.inst 14)])⟩,
    ⟨17, 10, (.try (.inst 16) #[⟨18, 13, (.errCode (.inst 16))⟩,
    ⟨38, 2, (.line 4)⟩,
    ⟨19, 1, (.wrapErr (.inst 18))⟩,
    ⟨20, 7, (.ret (.inst 19))⟩])⟩,
    ⟨21, 4, (.intCast false (.inst 17))⟩,
    ⟨39, 2, (.line 4)⟩,
    ⟨22, 4, (.arith .add .checked (.inst 15) (.inst 21))⟩,
    ⟨23, 2, (.store (.inst 1) (.inst 22))⟩,
    ⟨40, 2, (.line 5)⟩,
    ⟨41, 2, (.dbg none none)⟩,
    ⟨24, 7, (.br 9 .void)⟩] #[⟨25, 7, (.br 6 .void)⟩])⟩])⟩,
    ⟨26, 6, (.arith .add .unchecked (.inst 8) (.int 6 (1 : Int)))⟩,
    ⟨27, 2, (.store (.inst 3) (.inst 26))⟩,
    ⟨28, 7, (.repeat 7)⟩]) env).run (Frame.setCell (Frame.setCell st 1 (some (Value.int false 32 s.total))) 3 (some (Value.int false 64 s.local3)))).run m =
      (fun r => ((enc_sumDigits r.1, (Frame.setCell (Frame.setCell st 1 (some (Value.int false 32 r.2.total))) 3 (some (Value.int false 64 r.2.local3)))), m)) <$> (Errors.sumDigits.loop7 a0 x5).run s := by
  conv => rhs; rw [Errors.sumDigits.loop7]
  simp (maxSteps := 2000000) only [air_sumDigits_name, air_sumDigits_dialect, air_sumDigits_body, air_sumDigits_types, air_sumDigits_layouts, air_sumDigits_params, air_sumDigits_abiCalls, air_sumDigits_ioModel, air_sem, enc_sumDigits, policy_sumDigits, entry_sumDigits, frame_sumDigits, source_2, callee_0, bound_0, viewGen, typed_parseDigit_ok, execFuncV, view_sumDigits, len_of_size hs0, hs0, r0, h0, h5, h1, h3, Env.val, Frame.cell]
  all_goals repeat (first
    | with_reducible rfl
    | (refine bind_congr (Prod.forall.2 fun _ _ => ?_); try dsimp only)
    | (refine bind_congr fun _ => ?_)
    | (refine ite_congr rfl (fun _ => ?_) fun _ => ?_)
    | (split <;> simp (config := { failIfUnchanged := false }) (maxSteps := 2000000) only [air_sumDigits_name, air_sumDigits_dialect, air_sumDigits_body, air_sumDigits_types, air_sumDigits_layouts, air_sumDigits_params, air_sumDigits_abiCalls, air_sumDigits_ioModel, air_sem, enc_sumDigits, policy_sumDigits, entry_sumDigits, frame_sumDigits, source_2, callee_0, bound_0, viewGen, typed_parseDigit_ok, execFuncV, view_sumDigits, len_of_size hs0, hs0, r0, h0, h5, h1, h3, Env.val, Frame.cell, Exit.again, exitOk])
    | rfl)

theorem sumDigits_loop7_comm (m₀ : Zig.Mem) (a0 : Array (BitVec 8)) (p0 : Zig.Slice) (hs0 : a0.size = p0.len.toNat) (r0 : readAt m₀ (Zig.readSlice (BitVec 8) 1 p0) = pure a0) (args : List Value) (slots : List (InstId × Zig.Ptr)) (env : Env) (st : Frame) (x5 : BitVec 64)
    (h0 : env 0 = some (0, (Value.slice p0))) (h5 : env 5 = some (6, (Value.int false 64 x5))) (h1 : env 1 = some (3, .cell 1 3 [])) (h3 : env 3 = some (5, .cell 3 5 [])) (s : Errors.sumDigitsLocals) (m : Zig.Mem) :
    ((execLoop ⟨program, air_sumDigits, args, (viewGen m₀), (view_sumDigits a0), slots⟩ 7 #[⟨8, 6, (.load (.inst 3))⟩,
    ⟨9, 2, (.block #[⟨10, 8, (.bitcast false (.inst 8))⟩,
    ⟨11, 8, (.bitcast false (.inst 5))⟩,
    ⟨12, 9, (.cmp .lt (.inst 10) (.inst 11))⟩,
    ⟨13, 7, (.condBr (.inst 12) #[⟨14, 10, (.sliceElemVal (.inst 0) (.inst 8))⟩,
    ⟨35, 2, (.dbg (some "c") (some (.inst 14)))⟩,
    ⟨36, 2, (.line 4)⟩,
    ⟨15, 4, (.load (.inst 1))⟩,
    ⟨37, 2, (.line 4)⟩,
    ⟨16, 11, (.call (.func "errors.parseDigit" false none) #[(.inst 14)])⟩,
    ⟨17, 10, (.try (.inst 16) #[⟨18, 13, (.errCode (.inst 16))⟩,
    ⟨38, 2, (.line 4)⟩,
    ⟨19, 1, (.wrapErr (.inst 18))⟩,
    ⟨20, 7, (.ret (.inst 19))⟩])⟩,
    ⟨21, 4, (.intCast false (.inst 17))⟩,
    ⟨39, 2, (.line 4)⟩,
    ⟨22, 4, (.arith .add .checked (.inst 15) (.inst 21))⟩,
    ⟨23, 2, (.store (.inst 1) (.inst 22))⟩,
    ⟨40, 2, (.line 5)⟩,
    ⟨41, 2, (.dbg none none)⟩,
    ⟨24, 7, (.br 9 .void)⟩] #[⟨25, 7, (.br 6 .void)⟩])⟩])⟩,
    ⟨26, 6, (.arith .add .unchecked (.inst 8) (.int 6 (1 : Int)))⟩,
    ⟨27, 2, (.store (.inst 3) (.inst 26))⟩,
    ⟨28, 7, (.repeat 7)⟩] env).run (Frame.setCell (Frame.setCell st 1 (some (Value.int false 32 s.total))) 3 (some (Value.int false 64 s.local3)))).run m =
      (fun r => (mapRes enc_sumDigits (fun s : Errors.sumDigitsLocals => (Frame.setCell (Frame.setCell st 1 (some (Value.int false 32 s.total))) 3 (some (Value.int false 64 s.local3)))) r, m)) <$> (Zig.loop (Errors.sumDigits.loop7 a0 x5) Errors.sumDigits.again7).run s := by
  unfold execLoop
  exact loop_comm_pure _ _ (Exit.again 7) Errors.sumDigits.again7 enc_sumDigits (fun s : Errors.sumDigitsLocals => (Frame.setCell (Frame.setCell st 1 (some (Value.int false 32 s.total))) 3 (some (Value.int false 64 s.local3))))
    (fun s m => sumDigits_loop7_body m₀ a0 p0 hs0 r0 args slots env st x5 h0 h5 h1 h3 s m)
    (by intro e; cases e <;> rfl) s m

theorem sumDigits_loop7_exits (m₀ : Zig.Mem) (a0 : Array (BitVec 8)) (p0 : Zig.Slice) (hs0 : a0.size = p0.len.toNat) (r0 : readAt m₀ (Zig.readSlice (BitVec 8) 1 p0) = pure a0) (x5 : BitVec 64) (s : Errors.sumDigitsLocals) (r : Errors.sumDigitsExit × Errors.sumDigitsLocals)
    (hr : ((Zig.loop (Errors.sumDigits.loop7 a0 x5) Errors.sumDigits.again7).run s).run = some (.ok r)) :
    Exit.again 7 (enc_sumDigits r.1) = false ∧ exitOk [6] [] (enc_sumDigits r.1) = true := by
  let env : Env := (Env.set (Env.set (Env.set (Env.set (fun _ => none) 0 0 (Value.slice p0)) 5 6 (Value.int false 64 x5)) 1 3 (.cell 1 3 [])) 3 5 (.cell 3 5 []))
  exact ok_transfer_pure (F := fun s : Errors.sumDigitsLocals => (Frame.setCell (Frame.setCell ({} : Frame) 1 (some (Value.int false 32 s.total))) 3 (some (Value.int false 64 s.local3))))
    (fun m => sumDigits_loop7_comm m₀ a0 p0 hs0 r0 [] [] env {} x5 (by simp [env, Env.set]) (by simp [env, Env.set]) (by simp [env, Env.set]) (by simp [env, Env.set]) s m)
    (execLoop_ok _ 7 _ env [6] [] (by simp [wfBody, wfInst, wfCases])) r hr

theorem sumDigits_loop7 (m₀ : Zig.Mem) (a0 : Array (BitVec 8)) (args : List Value) (slots : List (InstId × Zig.Ptr)) (env : Env) (st : Frame) (B : Array Inst)
    (hB : B = #[⟨8, 6, (.load (.inst 3))⟩,
    ⟨9, 2, (.block #[⟨10, 8, (.bitcast false (.inst 8))⟩,
    ⟨11, 8, (.bitcast false (.inst 5))⟩,
    ⟨12, 9, (.cmp .lt (.inst 10) (.inst 11))⟩,
    ⟨13, 7, (.condBr (.inst 12) #[⟨14, 10, (.sliceElemVal (.inst 0) (.inst 8))⟩,
    ⟨35, 2, (.dbg (some "c") (some (.inst 14)))⟩,
    ⟨36, 2, (.line 4)⟩,
    ⟨15, 4, (.load (.inst 1))⟩,
    ⟨37, 2, (.line 4)⟩,
    ⟨16, 11, (.call (.func "errors.parseDigit" false none) #[(.inst 14)])⟩,
    ⟨17, 10, (.try (.inst 16) #[⟨18, 13, (.errCode (.inst 16))⟩,
    ⟨38, 2, (.line 4)⟩,
    ⟨19, 1, (.wrapErr (.inst 18))⟩,
    ⟨20, 7, (.ret (.inst 19))⟩])⟩,
    ⟨21, 4, (.intCast false (.inst 17))⟩,
    ⟨39, 2, (.line 4)⟩,
    ⟨22, 4, (.arith .add .checked (.inst 15) (.inst 21))⟩,
    ⟨23, 2, (.store (.inst 1) (.inst 22))⟩,
    ⟨40, 2, (.line 5)⟩,
    ⟨41, 2, (.dbg none none)⟩,
    ⟨24, 7, (.br 9 .void)⟩] #[⟨25, 7, (.br 6 .void)⟩])⟩])⟩,
    ⟨26, 6, (.arith .add .unchecked (.inst 8) (.int 6 (1 : Int)))⟩,
    ⟨27, 2, (.store (.inst 3) (.inst 26))⟩,
    ⟨28, 7, (.repeat 7)⟩])
    (h0 : env 0 = some (0, Value.slice (Value.toSlice (env.val 0)))) (h5 : env 5 = some (6, (Value.int false 64 (Value.toBV 64 (env.val 5))))) (h1 : env 1 = some (3, .cell 1 3 [])) (h3 : env 3 = some (5, .cell 3 5 [])) (hs0 : a0.size = (Value.toSlice (env.val 0)).len.toNat) (r0 : readAt m₀ (Zig.readSlice (BitVec 8) 1 (Value.toSlice (env.val 0))) = pure a0)
    (hc1 : st.cells 1 = some (Value.int false 32 (Value.toBV 32 (st.cell 1)))) (hc3 : st.cells 3 = some (Value.int false 64 (Value.toBV 64 (st.cell 3)))) :
    (execLoop ⟨program, air_sumDigits, args, (viewGen m₀), (view_sumDigits a0), slots⟩ 7 B env).run st =
      StateT.lift (mapRes enc_sumDigits (fun s : Errors.sumDigitsLocals => (Frame.setCell (Frame.setCell st 1 (some (Value.int false 32 s.total))) 3 (some (Value.int false 64 s.local3)))) <$>
        (Zig.loop (Errors.sumDigits.loop7 a0 (Value.toBV 64 (env.val 5))) Errors.sumDigits.again7).run { (default : Errors.sumDigitsLocals) with total := (Value.toBV 32 (st.cell 1)), local3 := (Value.toBV 64 (st.cell 3)) }) := by
  subst hB
  have e : (Frame.setCell (Frame.setCell st 1 (some (Value.int false 32 { (default : Errors.sumDigitsLocals) with total := (Value.toBV 32 (st.cell 1)), local3 := (Value.toBV 64 (st.cell 3)) }.total))) 3 (some (Value.int false 64 { (default : Errors.sumDigitsLocals) with total := (Value.toBV 32 (st.cell 1)), local3 := (Value.toBV 64 (st.cell 3)) }.local3))) = st := by
    dsimp only
    rw [Frame.setCell_eq _ _ _ hc1, Frame.setCell_eq _ _ _ hc3]
  conv => lhs; rw [← e]
  apply StateT.ext; intro m
  rw [lift_map_run]
  exact sumDigits_loop7_comm m₀ a0 (Value.toSlice (env.val 0)) hs0 r0 args slots env st (Value.toBV 64 (env.val 5)) h0 h5 h1 h3 { (default : Errors.sumDigitsLocals) with total := (Value.toBV 32 (st.cell 1)), local3 := (Value.toBV 64 (st.cell 3)) } m

/-- `errors.sumDigits` run with the items of its slices as a view equals the generated definition. -/
theorem sumDigits_view (m₀ : Zig.Mem) (p0 : Zig.Slice) (a0 : Array (BitVec 8)) (hs0 : a0.size = p0.len.toNat) (r0 : readAt m₀ (Zig.readSlice (BitVec 8) 1 p0) = pure a0) (m : Zig.Mem) :
    (execFuncV program (viewGen m₀) (view_sumDigits a0) air_sumDigits [Value.slice p0]).run m =
      (fun v => ((Value.ofExcept (fun x => (Value.int false 32 x)) v), m)) <$> Errors.sumDigits a0 := by
  conv => rhs; rw [Errors.sumDigits]
  simp (maxSteps := 2000000) only [air_sumDigits_name, air_sumDigits_dialect, air_sumDigits_body, air_sumDigits_types, air_sumDigits_layouts, air_sumDigits_params, air_sumDigits_abiCalls, air_sumDigits_ioModel, air_sem, enc_sumDigits, policy_sumDigits, entry_sumDigits, frame_sumDigits, source_2, callee_0, bound_0, viewGen, typed_parseDigit_ok, execFuncV, view_sumDigits, len_of_size hs0, hs0, r0, sumDigits_loop7, Env.val, Frame.cell]
  all_goals repeat (first
    | with_reducible rfl
    | (refine bind_congr_ok _ _ (fun r hr => sumDigits_loop7_exits m₀ a0 p0 hs0 r0 _ _ r hr) ?_
       rintro ⟨e, s⟩ ⟨ha, hk⟩
       cases e <;> simp (config := { failIfUnchanged := false }) (maxSteps := 2000000) only [air_sumDigits_name, air_sumDigits_dialect, air_sumDigits_body, air_sumDigits_types, air_sumDigits_layouts, air_sumDigits_params, air_sumDigits_abiCalls, air_sumDigits_ioModel, air_sem, enc_sumDigits, policy_sumDigits, entry_sumDigits, frame_sumDigits, source_2, callee_0, bound_0, viewGen, typed_parseDigit_ok, execFuncV, view_sumDigits, len_of_size hs0, hs0, r0, sumDigits_loop7, Env.val, Frame.cell, Exit.again, exitOk] at ha hk ⊢)
    | (refine bind_congr (Prod.forall.2 fun _ _ => ?_); try dsimp only)
    | (refine bind_congr fun _ => ?_)
    | (refine ite_congr rfl (fun _ => ?_) fun _ => ?_)
    | (split <;> simp (config := { failIfUnchanged := false }) (maxSteps := 2000000) only [air_sumDigits_name, air_sumDigits_dialect, air_sumDigits_body, air_sumDigits_types, air_sumDigits_layouts, air_sumDigits_params, air_sumDigits_abiCalls, air_sumDigits_ioModel, air_sem, enc_sumDigits, policy_sumDigits, entry_sumDigits, frame_sumDigits, source_2, callee_0, bound_0, viewGen, typed_parseDigit_ok, execFuncV, view_sumDigits, len_of_size hs0, hs0, r0, sumDigits_loop7, Env.val, Frame.cell, Exit.again, exitOk])
    | rfl)

/-- `errors.sumDigits` at a caller: when its calls answer as `viewGen`, so does the function. -/
theorem sumDigits_call (le : Bool) (call : Oracle)
    (hcall : ∀ n ∈ (["errors.parseDigit"] : List String), ∀ (m₀ : Zig.Mem) (args : List Value) (m : Zig.Mem), m₀.ClockWf →
      viewReady m₀ n args → UpToReads m₀ m →
      RelLe le (fun p q => p.1 = q.1 ∧ p.1.noPtr = true ∧ UpToReads m₀ p.2 ∧ q.2 = m₀)
        ((call n args).run m) ((viewGen m₀ n args).run m₀)) :
    ∀ (m₀ : Zig.Mem) (args : List Value) (m : Zig.Mem), m₀.ClockWf →
      viewReady m₀ "errors.sumDigits" args → UpToReads m₀ m →
      RelLe le (fun p q => p.1 = q.1 ∧ p.1.noPtr = true ∧ UpToReads m₀ p.2 ∧ q.2 = m₀)
        ((execFunc program call air_sumDigits args).run m) ((viewGen m₀ "errors.sumDigits" args).run m₀) := by
  intro m₀ args m hwf
  by_cases h : typed_sumDigits args = true
  ·
    replace h : argsOk air_sumDigits [0] args = true := h
    obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
    obtain rfl := argsOk_nil h
    replace h0 : valOk (.ptr "slice" true 10) v0 = true := h0
    rw [valOk_slice h0]
    generalize v0.toSlice = p0
    intro hr hm
    simp only [viewReady] at hr
    obtain ⟨a0, r0⟩ := hr _ rfl
    obtain ⟨m0, l0⟩ := readAt_ok r0
    obtain ⟨v0, hs0, -⟩ := holds_of_readSlice (f := air_sumDigits) (t := 10) (a := 1)
      (fun x => (Value.int false 8 x)) l0 hwf (fun q al => by simp only [air_sem, source_2, callee_0, bound_0])
      (fun size al h => by
        simp only [air_sem, source_2, callee_0, bound_0, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        decide)
    rw [viewGen_sumDigits m₀ p0 a0 r0]
    refine RelLe.answer ?_ (by intro v; first | rfl | (cases v <;> rfl))
    rw [← sumDigits_view m₀ p0 a0 hs0 r0 m₀]
    refine execFunc_viewCalls le program air_sumDigits _ call (viewGen m₀) (view_sumDigits a0) viewTy_sumDigits [⟨"errors.parseDigit", []⟩]
      (by simp only [roBody, Walk.everyBody, Walk.everyInst, Walk.everyCases, roInst, ViewCall.fits, argAt, air_sem, source_2, callee_0, bound_0, view_sumDigits, viewTy_sumDigits,
          List.find?_cons, List.find?_nil, cond_true, cond_false, Option.isSome_some, List.any_cons, List.any_nil, Option.any_some])
      ⟨by simp [Value.noPtr], ?_⟩ policy_sumDigits (GlobalsRo.of_noBlocks (by decide) m₀) ?_ hm
    ·
      intro k items idx t hk ha
      simp only [view_sumDigits] at hk
      split at hk
      · cases hk
        subst_vars
        rw [show argAt air_sumDigits 0 = some (0, 0) from rfl] at ha
        cases ha
        exact ⟨p0, 1, rfl, rfl, v0, by simp [Value.noPtr]⟩
      all_goals cases hk
    · intro c hc vs m hs hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · refine hcall "errors.parseDigit" (by decide) m₀ vs m hwf ?_ hm
        simp only [viewReady]
  · intro _ _
    simp only [viewGen, h, Bool.false_eq_true, ite_false]
    rw [execFunc]
    split
    · exact absurd ‹_› h
    · exact .inr relR_stuck

theorem sumDigits_answer : ∀ (m₀ : Zig.Mem) (args : List Value) (m : Zig.Mem), m₀.ClockWf →
      viewReady m₀ "errors.sumDigits" args → UpToReads m₀ m →
      RelLe false (fun p q => p.1 = q.1 ∧ p.1.noPtr = true ∧ UpToReads m₀ p.2 ∧ q.2 = m₀)
        ((run program "errors.sumDigits" args).run m) ((viewGen m₀ "errors.sumDigits" args).run m₀) := by
  intro m₀ args m hwf hr hm
  rw [run_of_lookup lookup_sumDigits]
  refine sumDigits_call false (run program) ?_ m₀ args m hwf hr hm
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl
  · exact parseDigit_answer

/-- `errors.sumDigits`, called with the items its caller read (`Zig.readSlice`, from `m`): the program
has the generated definition's values and errors, and its memory is `m` up to read entries of
the running thread (`UpToReads`). -/
theorem sumDigits_run (p0 : Zig.Slice) (m : Zig.Mem) (hwf : m.ClockWf)
    (a0 : Array (BitVec 8)) (m0 : Zig.Mem)
    (r0 : ((Zig.readSlice (BitVec 8) 1 p0).run m).run = some (.ok (a0, m0))) :
    RelR (fun p q => p.1 = q.1 ∧ UpToReads m p.2 ∧ q.2 = m)
      ((run program "errors.sumDigits" [Value.slice p0]).run m)
      ((fun v => ((Value.ofExcept (fun x => (Value.int false 32 x)) v), m)) <$> Errors.sumDigits a0) := by
  have h := sumDigits_answer m [Value.slice p0] m hwf
    (by simp only [viewReady]; exact (fun s h => by cases h; exact ⟨a0, readAt_of_run r0⟩)) (UpToReads.refl m)
  rw [viewGen_sumDigits m p0 a0 (readAt_of_run r0)] at h
  exact relR_mono (relLe_false.1 h) fun _ _ h => ⟨h.1, h.2.2⟩

/-- The functions certified through a view of their slices, by fully qualified name. -/
def views : Table := [
  "errors.sumDigits"]

/-! ## The exported functions

`<f>_raw` is the theorem of `<f>` about the function before every Canon rewrite. By function:

* `errors.digitOrZero` raw: an equality
* `errors.parseDigit` raw: an equality
* `errors.sumDigits` raw: an equality
-/

/-- `errors.digitOrZero` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_0 : Func :=
  { source_0 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 1, (.line 2)⟩,
    ⟨2, 0, (.block #[⟨3, 1, (.line 2)⟩,
    ⟨4, 2, (.call (.func "errors.parseDigit" false none) #[(.inst 0)])⟩,
    ⟨5, 4, (.isNonErr (.inst 4))⟩,
    ⟨10, 5, (.condBr (.inst 5) #[⟨6, 0, (.errPayload (.inst 4))⟩,
    ⟨7, 5, (.br 2 (.inst 6))⟩] #[⟨8, 6, (.errCode (.inst 4))⟩,
    ⟨9, 5, (.br 2 (.int 0 (0 : Int)))⟩])⟩])⟩,
    ⟨11, 1, (.line 2)⟩,
    ⟨12, 5, (.ret (.inst 2))⟩] }

/-- `errors.parseDigit` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_1 : Func :=
  { source_1 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 2, (.line 2)⟩,
    ⟨2, 2, (.block #[⟨3, 3, (.cmp .lt (.inst 0) (.int 0 (48 : Int)))⟩,
    ⟨4, 3, (.block #[⟨8, 4, (.condBr (.inst 3) #[⟨5, 4, (.br 4 (.bool true))⟩] #[⟨6, 3, (.cmp .gt (.inst 0) (.int 0 (57 : Int)))⟩,
    ⟨7, 4, (.br 4 (.inst 6))⟩])⟩])⟩,
    ⟨12, 4, (.condBr (.inst 4) #[⟨9, 2, (.line 2)⟩,
    ⟨10, 4, (.ret (.errUnionErr 1 "NotDigit"))⟩] #[⟨11, 4, (.br 2 .void)⟩])⟩])⟩,
    ⟨13, 2, (.line 3)⟩,
    ⟨14, 0, (.arith .sub .checked (.inst 0) (.int 0 (48 : Int)))⟩,
    ⟨15, 2, (.line 3)⟩,
    ⟨16, 1, (.wrapErrPayload (.inst 14))⟩,
    ⟨17, 4, (.ret (.inst 16))⟩] }

/-- `errors.sumDigits` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_2 : Func :=
  { source_2 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 2, (.line 2)⟩,
    ⟨2, 3, .alloc⟩,
    ⟨3, 2, (.store (.inst 2) (.int 4 (0 : Int)))⟩,
    ⟨4, 2, (.dbg (some "total") (some (.inst 2)))⟩,
    ⟨5, 5, .alloc⟩,
    ⟨6, 2, (.store (.inst 5) (.int 6 (0 : Int)))⟩,
    ⟨7, 2, (.line 3)⟩,
    ⟨8, 6, (.sliceLen (.inst 0))⟩,
    ⟨9, 2, (.block #[⟨10, 7, (.loop #[⟨11, 6, (.load (.inst 5))⟩,
    ⟨12, 2, (.block #[⟨13, 8, (.bitcast false (.inst 11))⟩,
    ⟨14, 8, (.bitcast false (.inst 8))⟩,
    ⟨15, 9, (.cmp .lt (.inst 13) (.inst 14))⟩,
    ⟨35, 7, (.condBr (.inst 15) #[⟨16, 10, (.sliceElemVal (.inst 0) (.inst 11))⟩,
    ⟨17, 2, (.dbg (some "c") (some (.inst 16)))⟩,
    ⟨18, 2, (.line 4)⟩,
    ⟨19, 4, (.load (.inst 2))⟩,
    ⟨20, 2, (.line 4)⟩,
    ⟨21, 11, (.call (.func "errors.parseDigit" false none) #[(.inst 16)])⟩,
    ⟨26, 10, (.try (.inst 21) #[⟨22, 13, (.errCode (.inst 21))⟩,
    ⟨23, 2, (.line 4)⟩,
    ⟨24, 1, (.wrapErr (.inst 22))⟩,
    ⟨25, 7, (.ret (.inst 24))⟩])⟩,
    ⟨27, 4, (.intCast false (.inst 26))⟩,
    ⟨28, 2, (.line 4)⟩,
    ⟨29, 4, (.arith .add .checked (.inst 19) (.inst 27))⟩,
    ⟨30, 2, (.store (.inst 2) (.inst 29))⟩,
    ⟨31, 2, (.line 5)⟩,
    ⟨32, 2, (.dbg none none)⟩,
    ⟨33, 7, (.br 12 .void)⟩] #[⟨34, 7, (.br 9 .void)⟩])⟩])⟩,
    ⟨36, 6, (.arith .add .unchecked (.inst 11) (.int 6 (1 : Int)))⟩,
    ⟨37, 2, (.store (.inst 5) (.inst 36))⟩,
    ⟨38, 7, (.repeat 10)⟩])⟩])⟩,
    ⟨39, 2, (.line 6)⟩,
    ⟨40, 4, (.load (.inst 2))⟩,
    ⟨41, 2, (.line 6)⟩,
    ⟨42, 1, (.wrapErrPayload (.inst 40))⟩,
    ⟨43, 7, (.ret (.inst 42))⟩] }

/-- The exported program. -/
def rawProgram : Program := { program with funcs := #[raw_0, raw_1, raw_2] }

instance : Models rawProgram := .empty rfl

/-- The two programs differ in the bodies of their functions only. -/
theorem rawShells : program.funcs.toList.map shell = rawProgram.funcs.toList.map shell := rfl

theorem rawAlike : Alike rawProgram program :=
  .of_shells rawShells rfl (.inl rfl)

/-- The steps from `raw_0` to `source_0`. -/
def rawSteps_0 : List Step := [(.rename (.node (.node (.node .nil 0 0 (.node .nil 1 10 .nil)) 2 1 (.node (.node .nil 3 11 .nil) 4 2 (.node .nil 5 3 .nil))) 6 5 (.node (.node .nil 7 6 (.node .nil 8 7 .nil)) 9 8 (.node (.node .nil 10 4 .nil) 11 12 (.node .nil 12 9 .nil)))) (.node (.node (.node .nil 0 0 (.node .nil 1 2 .nil)) 2 4 (.node (.node .nil 3 5 .nil) 4 10 (.node .nil 5 6 .nil))) 6 7 (.node (.node .nil 7 8 (.node .nil 8 9 .nil)) 9 12 (.node (.node .nil 10 1 .nil) 11 3 (.node .nil 12 11 .nil)))) 13)]

/-- The steps from `raw_1` to `source_1`. -/
def rawSteps_1 : List Step := [(.rename (.node (.node (.node (.node .nil 0 0 .nil) 1 14 (.node .nil 2 1 .nil)) 3 2 (.node (.node .nil 4 3 .nil) 5 5 (.node .nil 6 6 (.node .nil 7 7 .nil)))) 8 4 (.node (.node (.node .nil 9 15 .nil) 10 9 (.node .nil 11 10 (.node .nil 12 8 .nil))) 13 16 (.node (.node .nil 14 11 .nil) 15 17 (.node .nil 16 12 (.node .nil 17 13 .nil))))) (.node (.node (.node (.node .nil 0 0 .nil) 1 2 (.node .nil 2 3 .nil)) 3 4 (.node (.node .nil 4 8 .nil) 5 5 (.node .nil 6 6 (.node .nil 7 7 .nil)))) 8 12 (.node (.node (.node .nil 9 10 .nil) 10 11 (.node .nil 11 14 (.node .nil 12 16 .nil))) 13 17 (.node (.node .nil 14 1 .nil) 15 9 (.node .nil 16 13 (.node .nil 17 15 .nil))))) 18)]

/-- The steps from `raw_2` to `source_2`. -/
def rawSteps_2 : List Step := [(.rename (.node (.node (.node (.node (.node .nil 0 0 .nil) 1 32 (.node .nil 2 1 (.node .nil 3 2 .nil))) 4 33 (.node (.node .nil 5 3 (.node .nil 6 4 .nil)) 7 34 (.node .nil 8 5 (.node .nil 9 6 .nil)))) 10 7 (.node (.node (.node .nil 11 8 .nil) 12 9 (.node .nil 13 10 (.node .nil 14 11 .nil))) 15 12 (.node (.node .nil 16 14 (.node .nil 17 35 .nil)) 18 36 (.node .nil 19 15 (.node .nil 20 37 .nil))))) 21 16 (.node (.node (.node (.node .nil 22 18 .nil) 23 38 (.node .nil 24 19 (.node .nil 25 20 .nil))) 26 17 (.node (.node .nil 27 21 (.node .nil 28 39 .nil)) 29 22 (.node .nil 30 23 (.node .nil 31 40 .nil)))) 32 41 (.node (.node (.node .nil 33 24 (.node .nil 34 25 .nil)) 35 13 (.node .nil 36 26 (.node .nil 37 27 .nil))) 38 28 (.node (.node .nil 39 42 (.node .nil 40 29 .nil)) 41 43 (.node .nil 42 30 (.node .nil 43 31 .nil)))))) (.node (.node (.node (.node (.node .nil 0 0 .nil) 1 2 (.node .nil 2 3 (.node .nil 3 5 .nil))) 4 6 (.node (.node .nil 5 8 (.node .nil 6 9 .nil)) 7 10 (.node .nil 8 11 (.node .nil 9 12 .nil)))) 10 13 (.node (.node (.node .nil 11 14 .nil) 12 15 (.node .nil 13 35 (.node .nil 14 16 .nil))) 15 19 (.node (.node .nil 16 21 (.node .nil 17 26 .nil)) 18 22 (.node .nil 19 24 (.node .nil 20 25 .nil))))) 21 27 (.node (.node (.node (.node .nil 22 29 .nil) 23 30 (.node .nil 24 33 (.node .nil 25 34 .nil))) 26 36 (.node (.node .nil 27 37 (.node .nil 28 38 .nil)) 29 40 (.node .nil 30 42 (.node .nil 31 43 .nil)))) 32 1 (.node (.node (.node .nil 33 4 (.node .nil 34 7 .nil)) 35 17 (.node .nil 36 18 (.node .nil 37 20 .nil))) 38 23 (.node (.node .nil 39 28 (.node .nil 40 31 .nil)) 41 32 (.node .nil 42 39 (.node .nil 43 41 .nil)))))) 44)]

set_option maxHeartbeats 1000000 in
set_option cbv.maxSteps 1600000 in
set_option maxRecDepth 11500 in
/-- The steps from exported functions to the canonical ones, evaluated, and the names that each calls. -/
theorem raw_steps_0 :
    Walk.everyBody (callsTo false ["errors.parseDigit"]) source_0.body.toList = true ∧
    Step.chain .eq rawSteps_0 raw_0 = Step.chain .eq [] source_0 ∧
    Walk.everyBody (callsTo false ["errors.parseDigit"]) raw_0.body.toList = true ∧
    Walk.everyBody (callsTo false []) source_1.body.toList = true ∧
    Step.chain .eq rawSteps_1 raw_1 = Step.chain .eq [] source_1 ∧
    Walk.everyBody (callsTo false []) raw_1.body.toList = true ∧
    Walk.everyBody (callsTo false ["errors.parseDigit"]) source_2.body.toList = true ∧
    Step.chain .eq rawSteps_2 raw_2 = Step.chain .eq [] source_2 ∧
    Walk.everyBody (callsTo false ["errors.parseDigit"]) raw_2.body.toList = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cbv

theorem raw_bound_0 : Bound .eq raw_0 source_0 :=
  Step.bound_of_chain _ _ raw_steps_0.2.1 rfl

theorem raw_bound_1 : Bound .eq raw_1 source_1 :=
  Step.bound_of_chain _ _ raw_steps_0.2.2.2.2.1 rfl

theorem raw_bound_2 : Bound .eq raw_2 source_2 :=
  Step.bound_of_chain _ _ raw_steps_0.2.2.2.2.2.2.2.1 rfl

theorem rawRefs : _root_.Air2Lean.Eval.refs program.funcs = _root_.Air2Lean.Eval.refs rawProgram.funcs :=
  refs_of_shells rawShells

-- The exported program's step policy.
theorem rawPolicies_row_0 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_0
    ⟨2, false, false, false, false, [1], [], [1]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_1 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_1
    ⟨1, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_2 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_2
    ⟨0, false, false, false, false, [1], [], [1]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_all : _root_.Air2Lean.Eval.Rows policies_codes (_root_.Air2Lean.Eval.refs program.funcs) rawProgram.funcs.toList policies_rows :=
  ⟨rawPolicies_row_0, rawPolicies_row_1, rawPolicies_row_2, trivial⟩

theorem rawPolicies : rawProgram.tickPolicies =
    #[("errors.digitOrZero", { loop := false, entry := false, frame := false }),
      ("errors.parseDigit", { loop := false, entry := false, frame := false }),
      ("errors.sumDigits", { loop := false, entry := false, frame := false })] :=
  _root_.Air2Lean.Eval.tickPolicies_of policies_order rawRefs rawPolicies_all
    (by decide +kernel) (by decide +kernel) rfl policies_table

theorem rawFuncs_names : (rawProgram.funcs.toList.map (·.name)).Nodup := names_of_shells rawShells policies_names

theorem rawLookup_0 : rawProgram.lookup "errors.digitOrZero" = some raw_0 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 0 rfl rfl
theorem rawTick_0 : rawProgram.tickPolicy "errors.digitOrZero" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 0 rfl
theorem rawLookup_1 : rawProgram.lookup "errors.parseDigit" = some raw_1 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 1 rfl rfl
theorem rawTick_1 : rawProgram.tickPolicy "errors.parseDigit" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 1 rfl
theorem rawLookup_2 : rawProgram.lookup "errors.sumDigits" = some raw_2 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 2 rfl rfl
theorem rawTick_2 : rawProgram.tickPolicy "errors.sumDigits" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 2 rfl

def rawNames_eq : Table := ["errors.digitOrZero", "errors.parseDigit", "errors.sumDigits"]

def rawCalled_eq : Table := rawNames_eq

theorem raw_run_eq {n : String} (hn : n ∈ rawNames_eq) (args : List Value) :
    (run rawProgram n args) = (run program n args) :=
  have h : Linked .eq rawProgram program rawNames_eq := ⟨⟨raw_0, source_0, rawLookup_0, lookup_digitOrZero, raw_bound_0.mono (by decide)⟩, ⟨⟨raw_1, source_1, rawLookup_1, lookup_parseDigit, raw_bound_1.mono (by decide)⟩, ⟨⟨raw_2, source_2, rawLookup_2, lookup_sumDigits, raw_bound_2.mono (by decide)⟩, trivial⟩⟩⟩
  run_linked (r := .eq) (called := rawCalled_eq) h rawAlike (samePolicy_of ⟨rawTick_0.trans tick_digitOrZero.symm, ⟨rawTick_1.trans tick_parseDigit.symm, ⟨rawTick_2.trans tick_sumDigits.symm, trivial⟩⟩⟩)
    (closed_of_calls ⟨⟨raw_0, false, _, rawLookup_0, raw_steps_0.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_1, false, _, rawLookup_1, raw_steps_0.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_2, false, _, rawLookup_2, raw_steps_0.2.2.2.2.2.2.2.2, .inl rfl, by decide +kernel⟩, trivial⟩⟩⟩)
    (closed_of_calls ⟨⟨source_0, false, _, lookup_digitOrZero, raw_steps_0.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_1, false, _, lookup_parseDigit, raw_steps_0.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_2, false, _, lookup_sumDigits, raw_steps_0.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, trivial⟩⟩⟩)
    (fun _ h => .inl h) hn args

theorem rawClosedTable : Closed program table (table ++ []) = true :=
  closed_of_calls ⟨⟨source_0, false, _, lookup_digitOrZero, raw_steps_0.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_1, false, _, lookup_parseDigit, raw_steps_0.2.2.2.1, .inl rfl, by decide +kernel⟩, trivial⟩⟩

/-- `errors.digitOrZero`, as exported. -/
theorem digitOrZero_raw (p0 : BitVec 8) (m : Zig.Mem) :
    (run rawProgram "errors.digitOrZero" [(Value.int false 8 p0)]).run m =
      (fun v => ((Value.int false 8 v), m)) <$> Errors.digitOrZero p0 := by
  have h : (run program "errors.digitOrZero" [(Value.int false 8 p0)]).run m =
      (fun v => ((Value.int false 8 v), m)) <$> Errors.digitOrZero p0 := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact digitOrZero_eq p0 m
  rw [raw_run_eq (n := "errors.digitOrZero") (by decide) [(Value.int false 8 p0)]]
  exact h

/-- `errors.parseDigit`, as exported. -/
theorem parseDigit_raw (p0 : BitVec 8) (m : Zig.Mem) :
    (run rawProgram "errors.parseDigit" [(Value.int false 8 p0)]).run m =
      (fun v => ((Value.ofExcept (fun x => (Value.int false 8 x)) v), m)) <$> Errors.parseDigit p0 := by
  have h : (run program "errors.parseDigit" [(Value.int false 8 p0)]).run m =
      (fun v => ((Value.ofExcept (fun x => (Value.int false 8 x)) v), m)) <$> Errors.parseDigit p0 := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact parseDigit_run p0 m
  rw [raw_run_eq (n := "errors.parseDigit") (by decide) [(Value.int false 8 p0)]]
  exact h

/-- `errors.sumDigits`, as exported. -/
theorem sumDigits_raw (p0 : Zig.Slice) (m : Zig.Mem) (hwf : m.ClockWf)
    (a0 : Array (BitVec 8)) (m0 : Zig.Mem)
    (r0 : ((Zig.readSlice (BitVec 8) 1 p0).run m).run = some (.ok (a0, m0))) :
    RelR (fun p q => p.1 = q.1 ∧ UpToReads m p.2 ∧ q.2 = m)
      ((run rawProgram "errors.sumDigits" [Value.slice p0]).run m)
      ((fun v => ((Value.ofExcept (fun x => (Value.int false 32 x)) v), m)) <$> Errors.sumDigits a0) := by
  have h : RelR (fun p q => p.1 = q.1 ∧ UpToReads m p.2 ∧ q.2 = m)
      ((run program "errors.sumDigits" [Value.slice p0]).run m)
      ((fun v => ((Value.ofExcept (fun x => (Value.int false 32 x)) v), m)) <$> Errors.sumDigits a0) := by
    exact sumDigits_run p0 m hwf a0 m0 r0
  rw [raw_run_eq (n := "errors.sumDigits") (by decide) [Value.slice p0]]
  exact h

end Errors.AirCert
