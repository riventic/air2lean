-- air2lean AIR semantics certificate (docs/air-semantics.md). Generated; do not edit.
import Air2Lean.SemView
import Air2Lean.SemLocals
import Air2Lean.CertEquations
import Air2Lean.PolicyTable
import Air2Lean.CertCallees
import Air2Lean.CertAnswers
import Proofs.Options.Gen

set_option linter.unusedSimpArgs false

noncomputable section

namespace Options.AirCert

open Air2Lean Air2Lean.Sem

/-! Certified: `options.find`, `options.findOr`, `options.firstIndexPlusOne`

Outside the certificate fragment:

(none)

The Canon rewrites that fired on each function (`Raw.canonicalizeTraced`); a certificate
is over the canonical AIR, so they are trusted (docs/air-semantics.md §Canonicalization), but not
by a theorem about an exported function (`_raw`).
A rewrite is not listed where its actual input and output are natively bound (TRU-02) to a
generic theorem (`CanonCertificate.bound`, whose theorems docs/air-semantics.md
§Canonicalization lists); that binding is per function, and the program-level renaming
stays trusted:

* `options.find` trusted-Canon: none
* `options.findOr` trusted-Canon: none
* `options.firstIndexPlusOne` trusted-Canon: none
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
"options.find"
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
(nat_lit 26)
(@_root_.instOfNatNat
(nat_lit 26)))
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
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
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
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
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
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
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7))))))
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))))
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
(@_root_.Air2Lean.Op.cmp
@_root_.Air2Lean.CmpOp.lt
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9))))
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
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.Air2Lean.Op.condBr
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7))))))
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
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"v")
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
(nat_lit 28)
(@_root_.instOfNatNat
(nat_lit 28)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"i")
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))))))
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
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.cmp
@_root_.Air2Lean.CmpOp.eq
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.Air2Lean.Op.condBr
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.wrapOptional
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
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))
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
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14)))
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
(nat_lit 31)
(@_root_.instOfNatNat
(nat_lit 31)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
(nat_lit 32)
(@_root_.instOfNatNat
(nat_lit 32)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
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
(nat_lit 22)
(@_root_.instOfNatNat
(nat_lit 22)))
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7))))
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
(nat_lit 23)
(@_root_.instOfNatNat
(nat_lit 23)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.Air2Lean.Op.repeat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))))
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.optNull
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))))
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
(@_root_.Air2Lean.Ty.optional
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5))))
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
"options.find"
(@_root_.Option.some
@_root_.String
"root")
"options.find"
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
"options.findOr"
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
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"options.find"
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
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
(@_root_.List.nil
@_root_.Air2Lean.Val))))))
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
(@_root_.Air2Lean.Op.isNonNull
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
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
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.optPayload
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))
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
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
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
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))))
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
(@_root_.Air2Lean.Ty.optional
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn ([]const u32, u32) ?usize")
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.bool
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
"options.findOr"
(@_root_.Option.some
@_root_.String
"root")
"options.findOr"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"options.find"
(@_root_.Option.some
@_root_.String
"root")
"options.find"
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
"options.firstIndexPlusOne"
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
(nat_lit 12)
(@_root_.instOfNatNat
(nat_lit 12)))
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"options.find"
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
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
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
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.Air2Lean.Op.isNonNull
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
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
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"debug.FullPanic((function 'defaultPanic')).unwrapNull"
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
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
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
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.optPayload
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
@_root_.Air2Lean.Mode.checked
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
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15)))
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
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))))))))))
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
(@_root_.Air2Lean.Ty.optional
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn ([]const u32, u32) ?usize")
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
"options.firstIndexPlusOne"
(@_root_.Option.some
@_root_.String
"root")
"options.firstIndexPlusOne"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"options.find"
(@_root_.Option.some
@_root_.String
"root")
"options.find"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"debug.FullPanic((function 'defaultPanic')).unwrapNull"
(@_root_.Option.some
@_root_.String
"std")
"debug.FullPanic((function 'defaultPanic')).unwrapNull"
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
def program : _root_.Air2Lean.Program := { funcs := #[source_0, source_1, source_2], models := (@_root_.List.toArray
@_root_.Air2Lean.ModelBinding
(@_root_.List.nil
@_root_.Air2Lean.ModelBinding)) }

/-- The program has no registry model (`Sem.Models`). -/
instance : Models program := .empty rfl

/-- A number for each name that the step policies of `program` read (`Eval.nameCode`). -/
def policies_codes : List Nat :=
  [32767691264130327586550851815, 2460414033807030782720229626593450, 706049875721659073979076039078432340972536043840383036656953, 22679976644000939437019972424165867351824284194558374009434956253938515230848310551466797552732187442851510218808641295251419028]

theorem policies_row_0 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_0
    ⟨0, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_1 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_1
    ⟨1, false, false, false, false, [0], [], [0]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_2 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_2
    ⟨2, false, false, false, false, [0], [], [0, 3]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

/-- The rows of the functions of `program`. -/
def policies_rows : List _root_.Air2Lean.Eval.Fn :=
  [⟨0, false, false, false, false, [], [], []⟩,
    ⟨1, false, false, false, false, [0], [], [0]⟩,
    ⟨2, false, false, false, false, [0], [], [0, 3]⟩]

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
    #[("options.find", { loop := false, entry := false, frame := false }),
      ("options.findOr", { loop := false, entry := false, frame := false }),
      ("options.firstIndexPlusOne", { loop := false, entry := false, frame := false })] :=
  _root_.Air2Lean.Eval.tickPolicies_of policies_order rfl policies_all
    (by decide +kernel) (by decide +kernel) rfl policies_table

/-- The decoded canonical AIR of `options.find` in the original program. -/
def air_find : _root_.Air2Lean.Func := source_0

theorem lookup_find : program.lookup "options.find" = some air_find :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 0 rfl rfl
theorem tick_find : program.tickPolicy "options.find" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 0 rfl
theorem policy_find : program.ticked "options.find" = false := congrArg _root_.Air2Lean.TickPolicy.loop tick_find
theorem entry_find : program.entryTicked "options.find" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_find
theorem frame_find : program.framed "options.find" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_find

/-- The decoded canonical AIR of `options.findOr` in the original program. -/
def air_findOr : _root_.Air2Lean.Func := source_1

theorem lookup_findOr : program.lookup "options.findOr" = some air_findOr :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 1 rfl rfl
theorem tick_findOr : program.tickPolicy "options.findOr" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 1 rfl
theorem policy_findOr : program.ticked "options.findOr" = false := congrArg _root_.Air2Lean.TickPolicy.loop tick_findOr
theorem entry_findOr : program.entryTicked "options.findOr" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_findOr
theorem frame_findOr : program.framed "options.findOr" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_findOr

/-- The decoded canonical AIR of `options.firstIndexPlusOne` in the original program. -/
def air_firstIndexPlusOne : _root_.Air2Lean.Func := source_2

theorem lookup_firstIndexPlusOne : program.lookup "options.firstIndexPlusOne" = some air_firstIndexPlusOne :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 2 rfl rfl
theorem tick_firstIndexPlusOne : program.tickPolicy "options.firstIndexPlusOne" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 2 rfl
theorem policy_firstIndexPlusOne : program.ticked "options.firstIndexPlusOne" = false := congrArg _root_.Air2Lean.TickPolicy.loop tick_firstIndexPlusOne
theorem entry_firstIndexPlusOne : program.entryTicked "options.firstIndexPlusOne" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_firstIndexPlusOne
theorem frame_firstIndexPlusOne : program.framed "options.firstIndexPlusOne" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_firstIndexPlusOne

theorem air_find_name : air_find.name = "options.find" := rfl
theorem air_find_dialect : air_find.dialect = { version := Air2Lean.ZigVersion.v0_15_2, arch := "x86_64", os := "linux", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["64bit", "cmov", "cx8", "fxsr", "idivq_to_divl", "macrofusion", "mmx", "nopl", "slow_3ops_lea", "slow_incdec", "sse", "sse2", "vzeroupper", "x87"], linkLibc := (some false), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_find_body : air_find.body =
  #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 1, (.arg 1)⟩,
    ⟨2, 3, .alloc⟩,
    ⟨3, 4, (.store (.inst 2) (.int 5 (0 : Int)))⟩,
    ⟨26, 4, (.line 2)⟩,
    ⟨4, 5, (.sliceLen (.inst 0))⟩,
    ⟨5, 4, (.block #[⟨6, 6, (.loop #[⟨7, 5, (.load (.inst 2))⟩,
    ⟨8, 4, (.block #[⟨9, 7, (.bitcast false (.inst 7))⟩,
    ⟨10, 7, (.bitcast false (.inst 4))⟩,
    ⟨11, 8, (.cmp .lt (.inst 9) (.inst 10))⟩,
    ⟨12, 6, (.condBr (.inst 11) #[⟨13, 1, (.sliceElemVal (.inst 0) (.inst 7))⟩,
    ⟨27, 4, (.dbg (some "v") (some (.inst 13)))⟩,
    ⟨28, 4, (.dbg (some "i") (some (.inst 7)))⟩,
    ⟨29, 4, (.line 3)⟩,
    ⟨14, 4, (.block #[⟨15, 8, (.cmp .eq (.inst 13) (.inst 1))⟩,
    ⟨16, 6, (.condBr (.inst 15) #[⟨30, 4, (.line 3)⟩,
    ⟨17, 2, (.wrapOptional (.inst 7))⟩,
    ⟨18, 6, (.ret (.inst 17))⟩] #[⟨19, 6, (.br 14 .void)⟩])⟩])⟩,
    ⟨31, 4, (.line 4)⟩,
    ⟨32, 4, (.dbg none none)⟩,
    ⟨20, 6, (.br 8 .void)⟩] #[⟨21, 6, (.br 5 .void)⟩])⟩])⟩,
    ⟨22, 5, (.arith .add .unchecked (.inst 7) (.int 5 (1 : Int)))⟩,
    ⟨23, 4, (.store (.inst 2) (.inst 22))⟩,
    ⟨24, 6, (.repeat 6)⟩])⟩])⟩,
    ⟨33, 4, (.line 5)⟩,
    ⟨25, 6, (.ret (.optNull 2))⟩] := rfl
theorem air_find_types : air_find.types = #[(.ptr "slice" true 1), (.int false 32), (.optional 5), (.ptr "one" false 5), .void, (.int false 64), .noreturn, (.int false 64), .bool] := rfl
theorem air_find_layouts : air_find.layouts = #[{ size := (some 16), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 16), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 8), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_find_params : air_find.params = #[0, 1] := rfl
theorem air_find_abiCalls : air_find.abiCalls = #[] := (rfl)
theorem air_find_ioModel : air_find.ioModel = .std := rfl
attribute [local air_sem] air_find_name air_find_dialect air_find_body air_find_types air_find_layouts air_find_params air_find_abiCalls air_find_ioModel


theorem air_find_slots : slotsOf air_find = [] := slotsOf_flat 7 (by decide +kernel)
theorem air_find_reg2 : regAlloc air_find 2 3 = true := regAlloc_flat 7 (by decide +kernel)
attribute [local air_sem ↓] air_find_slots air_find_reg2
attribute [local air_sem] air_find_reg2

theorem air_findOr_slots : slotsOf air_findOr = [] := slotsOf_flat 3 (by decide +kernel)
attribute [local air_sem ↓] air_findOr_slots

theorem air_firstIndexPlusOne_slots : slotsOf air_firstIndexPlusOne = [] := slotsOf_flat 3 (by decide +kernel)
attribute [local air_sem ↓] air_firstIndexPlusOne_slots

theorem plain_0 : plain .std ["options.find"] = true := by decide +kernel
theorem callee_0 : panicOf? "options.find" = none := (plain_at plain_0 0 rfl).1
theorem bound_0 : boundStdFn? "options.find" .std = none := (plain_at plain_0 0 rfl).2
theorem callee_1 : panicOf? "debug.FullPanic((function 'defaultPanic')).unwrapNull" = some .panic := rfl

def typed_find (args : List Value) : Bool := argsOk air_find air_find.params.toList args
theorem typed_find_ok (p0 : Zig.Slice) (p1 : BitVec 32) : typed_find [(Value.slice p0), (Value.int false 32 p1)] = true := rfl

def typed_findOr (args : List Value) : Bool := argsOk air_findOr air_findOr.params.toList args
theorem typed_findOr_ok (p0 : Zig.Slice) (p1 : BitVec 32) : typed_findOr [(Value.slice p0), (Value.int false 32 p1)] = true := rfl

def typed_firstIndexPlusOne (args : List Value) : Bool := argsOk air_firstIndexPlusOne air_firstIndexPlusOne.params.toList args
theorem typed_firstIndexPlusOne_ok (p0 : Zig.Slice) (p1 : BitVec 32) : typed_firstIndexPlusOne [(Value.slice p0), (Value.int false 32 p1)] = true := rfl

/-- The caller of a function read each of its slices (`Zig.readSlice`) from `m₀`. -/
def viewReady (m₀ : Zig.Mem) : String → List Value → Prop
  | "options.find", args =>
    (∀ s, args[0]? = some (Value.slice s) → ∃ a, readAt m₀ (Zig.readSlice (BitVec 32) 4 s) = pure a)
  | "options.findOr", args =>
    (∀ s, args[0]? = some (Value.slice s) → ∃ a, readAt m₀ (Zig.readSlice (BitVec 32) 4 s) = pure a)
  | "options.firstIndexPlusOne", args =>
    (∀ s, args[0]? = some (Value.slice s) → ∃ a, readAt m₀ (Zig.readSlice (BitVec 32) 4 s) = pure a)
  | _, _ => True

/-- The generated definitions as the answers to a view's calls, from the memory `m₀` of the
outermost call: each gets the items that `Zig.readSlice` reads there (`readAt`). -/
def viewGen (m₀ : Zig.Mem) : Oracle
  | "options.find", args =>
    if typed_find args then StateT.lift (do
      let a0 ← readAt m₀ (Zig.readSlice (BitVec 32) 4 ((args.getD 0 .void).toSlice))
      (fun v => (Value.ofOpt (fun x => (Value.int false 64 x)) v)) <$> Options.find a0 ((args.getD 1 .void).toBV 32))
    else StateT.lift stuck
  | "options.findOr", args =>
    if typed_findOr args then StateT.lift (do
      let a0 ← readAt m₀ (Zig.readSlice (BitVec 32) 4 ((args.getD 0 .void).toSlice))
      (fun v => (Value.int false 64 v)) <$> Options.findOr a0 ((args.getD 1 .void).toBV 32))
    else StateT.lift stuck
  | "options.firstIndexPlusOne", args =>
    if typed_firstIndexPlusOne args then StateT.lift (do
      let a0 ← readAt m₀ (Zig.readSlice (BitVec 32) 4 ((args.getD 0 .void).toSlice))
      (fun v => (Value.int false 64 v)) <$> Options.firstIndexPlusOne a0 ((args.getD 1 .void).toBV 32))
    else StateT.lift stuck
  | _, _ => StateT.lift stuck

theorem viewGen_find (m₀ : Zig.Mem) (p0 : Zig.Slice) (a0 : Array (BitVec 32)) (r0 : readAt m₀ (Zig.readSlice (BitVec 32) 4 p0) = pure a0) (p1 : BitVec 32) (m : Zig.Mem) :
    (viewGen m₀ "options.find" [Value.slice p0, (Value.int false 32 p1)]).run m = (fun v => ((Value.ofOpt (fun x => (Value.int false 64 x)) v), m)) <$> Options.find a0 p1 := by
  simp only [viewGen, typed_find_ok, r0, air_sem]

theorem viewGen_findOr (m₀ : Zig.Mem) (p0 : Zig.Slice) (a0 : Array (BitVec 32)) (r0 : readAt m₀ (Zig.readSlice (BitVec 32) 4 p0) = pure a0) (p1 : BitVec 32) (m : Zig.Mem) :
    (viewGen m₀ "options.findOr" [Value.slice p0, (Value.int false 32 p1)]).run m = (fun v => ((Value.int false 64 v), m)) <$> Options.findOr a0 p1 := by
  simp only [viewGen, typed_findOr_ok, r0, air_sem]

theorem viewGen_firstIndexPlusOne (m₀ : Zig.Mem) (p0 : Zig.Slice) (a0 : Array (BitVec 32)) (r0 : readAt m₀ (Zig.readSlice (BitVec 32) 4 p0) = pure a0) (p1 : BitVec 32) (m : Zig.Mem) :
    (viewGen m₀ "options.firstIndexPlusOne" [Value.slice p0, (Value.int false 32 p1)]).run m = (fun v => ((Value.int false 64 v), m)) <$> Options.firstIndexPlusOne a0 p1 := by
  simp only [viewGen, typed_firstIndexPlusOne_ok, r0, air_sem]

/-- The items of `options.find`'s slice parameters, by their `arg` instruction. -/
def view_find (a0 : Array (BitVec 32)) : InstId → Option (Array Value) :=
  fun k => if k = 0 then some (a0.map (fun x => (Value.int false 32 x))) else none

/-- The item type of each viewed slice. -/
def viewTy_find : InstId → TyId :=
  fun k => if k = 0 then 1 else 0


/-- The generated exits of `options.find` as AIR exits. -/
def enc_find : Options.findExit → Exit
  | .ret v => .ret (Value.ofOpt (fun x => (Value.int false 64 x)) v)
  | .br14 => .br 14 .void
  | .br8 => .br 8 .void
  | .br5 => .br 5 .void
  | .rep6 => .rep 6

set_option maxHeartbeats 800000 in
theorem find_loop6_body (call : Oracle) (a0 : Array (BitVec 32)) (p0 : Zig.Slice) (hs0 : a0.size = p0.len.toNat) (args : List Value) (slots : List (InstId × Zig.Ptr)) (env : Env) (st : Frame) (x1 : BitVec 32) (x4 : BitVec 64)
    (h0 : env 0 = some (0, (Value.slice p0))) (h1 : env 1 = some (1, (Value.int false 32 x1))) (h4 : env 4 = some (5, (Value.int false 64 x4))) (h2 : env 2 = some (3, .cell 2 3 [])) (s : Options.findLocals) (m : Zig.Mem) :
    ((execIteration ⟨program, air_find, args, call, (view_find a0), slots⟩ (Array.toList #[⟨7, 5, (.load (.inst 2))⟩,
    ⟨8, 4, (.block #[⟨9, 7, (.bitcast false (.inst 7))⟩,
    ⟨10, 7, (.bitcast false (.inst 4))⟩,
    ⟨11, 8, (.cmp .lt (.inst 9) (.inst 10))⟩,
    ⟨12, 6, (.condBr (.inst 11) #[⟨13, 1, (.sliceElemVal (.inst 0) (.inst 7))⟩,
    ⟨27, 4, (.dbg (some "v") (some (.inst 13)))⟩,
    ⟨28, 4, (.dbg (some "i") (some (.inst 7)))⟩,
    ⟨29, 4, (.line 3)⟩,
    ⟨14, 4, (.block #[⟨15, 8, (.cmp .eq (.inst 13) (.inst 1))⟩,
    ⟨16, 6, (.condBr (.inst 15) #[⟨30, 4, (.line 3)⟩,
    ⟨17, 2, (.wrapOptional (.inst 7))⟩,
    ⟨18, 6, (.ret (.inst 17))⟩] #[⟨19, 6, (.br 14 .void)⟩])⟩])⟩,
    ⟨31, 4, (.line 4)⟩,
    ⟨32, 4, (.dbg none none)⟩,
    ⟨20, 6, (.br 8 .void)⟩] #[⟨21, 6, (.br 5 .void)⟩])⟩])⟩,
    ⟨22, 5, (.arith .add .unchecked (.inst 7) (.int 5 (1 : Int)))⟩,
    ⟨23, 4, (.store (.inst 2) (.inst 22))⟩,
    ⟨24, 6, (.repeat 6)⟩]) env).run (Frame.setCell st 2 (some (Value.int false 64 s.local2)))).run m =
      (fun r => ((enc_find r.1, (Frame.setCell st 2 (some (Value.int false 64 r.2.local2)))), m)) <$> (Options.find.loop6 a0 x1 x4).run s := by
  conv => rhs; rw [Options.find.loop6]
  simp (maxSteps := 2000000) only [air_find_name, air_find_dialect, air_find_body, air_find_types, air_find_layouts, air_find_params, air_find_abiCalls, air_find_ioModel, air_sem, enc_find, policy_find, entry_find, frame_find, source_0, execFuncV, view_find, len_of_size hs0, hs0, h0, h1, h4, h2, Env.val, Frame.cell]
  all_goals repeat (first
    | with_reducible rfl
    | (refine bind_congr fun _ => ?_)
    | (refine ite_congr rfl (fun _ => ?_) fun _ => ?_)
    | rfl)

theorem find_loop6_comm (call : Oracle) (a0 : Array (BitVec 32)) (p0 : Zig.Slice) (hs0 : a0.size = p0.len.toNat) (args : List Value) (slots : List (InstId × Zig.Ptr)) (env : Env) (st : Frame) (x1 : BitVec 32) (x4 : BitVec 64)
    (h0 : env 0 = some (0, (Value.slice p0))) (h1 : env 1 = some (1, (Value.int false 32 x1))) (h4 : env 4 = some (5, (Value.int false 64 x4))) (h2 : env 2 = some (3, .cell 2 3 [])) (s : Options.findLocals) (m : Zig.Mem) :
    ((execLoop ⟨program, air_find, args, call, (view_find a0), slots⟩ 6 #[⟨7, 5, (.load (.inst 2))⟩,
    ⟨8, 4, (.block #[⟨9, 7, (.bitcast false (.inst 7))⟩,
    ⟨10, 7, (.bitcast false (.inst 4))⟩,
    ⟨11, 8, (.cmp .lt (.inst 9) (.inst 10))⟩,
    ⟨12, 6, (.condBr (.inst 11) #[⟨13, 1, (.sliceElemVal (.inst 0) (.inst 7))⟩,
    ⟨27, 4, (.dbg (some "v") (some (.inst 13)))⟩,
    ⟨28, 4, (.dbg (some "i") (some (.inst 7)))⟩,
    ⟨29, 4, (.line 3)⟩,
    ⟨14, 4, (.block #[⟨15, 8, (.cmp .eq (.inst 13) (.inst 1))⟩,
    ⟨16, 6, (.condBr (.inst 15) #[⟨30, 4, (.line 3)⟩,
    ⟨17, 2, (.wrapOptional (.inst 7))⟩,
    ⟨18, 6, (.ret (.inst 17))⟩] #[⟨19, 6, (.br 14 .void)⟩])⟩])⟩,
    ⟨31, 4, (.line 4)⟩,
    ⟨32, 4, (.dbg none none)⟩,
    ⟨20, 6, (.br 8 .void)⟩] #[⟨21, 6, (.br 5 .void)⟩])⟩])⟩,
    ⟨22, 5, (.arith .add .unchecked (.inst 7) (.int 5 (1 : Int)))⟩,
    ⟨23, 4, (.store (.inst 2) (.inst 22))⟩,
    ⟨24, 6, (.repeat 6)⟩] env).run (Frame.setCell st 2 (some (Value.int false 64 s.local2)))).run m =
      (fun r => (mapRes enc_find (fun s : Options.findLocals => (Frame.setCell st 2 (some (Value.int false 64 s.local2)))) r, m)) <$> (Zig.loop (Options.find.loop6 a0 x1 x4) Options.find.again6).run s := by
  unfold execLoop
  exact loop_comm_pure _ _ (Exit.again 6) Options.find.again6 enc_find (fun s : Options.findLocals => (Frame.setCell st 2 (some (Value.int false 64 s.local2))))
    (fun s m => find_loop6_body call a0 p0 hs0 args slots env st x1 x4 h0 h1 h4 h2 s m)
    (by intro e; cases e <;> rfl) s m

theorem find_loop6_exits (a0 : Array (BitVec 32)) (p0 : Zig.Slice) (hs0 : a0.size = p0.len.toNat) (x1 : BitVec 32) (x4 : BitVec 64) (s : Options.findLocals) (r : Options.findExit × Options.findLocals)
    (hr : ((Zig.loop (Options.find.loop6 a0 x1 x4) Options.find.again6).run s).run = some (.ok r)) :
    Exit.again 6 (enc_find r.1) = false ∧ exitOk [5] [] (enc_find r.1) = true := by
  let env : Env := (Env.set (Env.set (Env.set (Env.set (fun _ => none) 0 0 (Value.slice p0)) 1 1 (Value.int false 32 x1)) 4 5 (Value.int false 64 x4)) 2 3 (.cell 2 3 []))
  exact ok_transfer_pure (F := fun s : Options.findLocals => (Frame.setCell ({} : Frame) 2 (some (Value.int false 64 s.local2))))
    (fun m => find_loop6_comm (fun _ _ => StateT.lift stuck) a0 p0 hs0 [] [] env {} x1 x4 (by simp [env, Env.set]) (by simp [env, Env.set]) (by simp [env, Env.set]) (by simp [env, Env.set]) s m)
    (execLoop_ok _ 6 _ env [5] [] (by simp [wfBody, wfInst, wfCases])) r hr

theorem find_loop6 (call : Oracle) (a0 : Array (BitVec 32)) (args : List Value) (slots : List (InstId × Zig.Ptr)) (env : Env) (st : Frame) (B : Array Inst)
    (hB : B = #[⟨7, 5, (.load (.inst 2))⟩,
    ⟨8, 4, (.block #[⟨9, 7, (.bitcast false (.inst 7))⟩,
    ⟨10, 7, (.bitcast false (.inst 4))⟩,
    ⟨11, 8, (.cmp .lt (.inst 9) (.inst 10))⟩,
    ⟨12, 6, (.condBr (.inst 11) #[⟨13, 1, (.sliceElemVal (.inst 0) (.inst 7))⟩,
    ⟨27, 4, (.dbg (some "v") (some (.inst 13)))⟩,
    ⟨28, 4, (.dbg (some "i") (some (.inst 7)))⟩,
    ⟨29, 4, (.line 3)⟩,
    ⟨14, 4, (.block #[⟨15, 8, (.cmp .eq (.inst 13) (.inst 1))⟩,
    ⟨16, 6, (.condBr (.inst 15) #[⟨30, 4, (.line 3)⟩,
    ⟨17, 2, (.wrapOptional (.inst 7))⟩,
    ⟨18, 6, (.ret (.inst 17))⟩] #[⟨19, 6, (.br 14 .void)⟩])⟩])⟩,
    ⟨31, 4, (.line 4)⟩,
    ⟨32, 4, (.dbg none none)⟩,
    ⟨20, 6, (.br 8 .void)⟩] #[⟨21, 6, (.br 5 .void)⟩])⟩])⟩,
    ⟨22, 5, (.arith .add .unchecked (.inst 7) (.int 5 (1 : Int)))⟩,
    ⟨23, 4, (.store (.inst 2) (.inst 22))⟩,
    ⟨24, 6, (.repeat 6)⟩])
    (h0 : env 0 = some (0, Value.slice (Value.toSlice (env.val 0)))) (h1 : env 1 = some (1, (Value.int false 32 (Value.toBV 32 (env.val 1))))) (h4 : env 4 = some (5, (Value.int false 64 (Value.toBV 64 (env.val 4))))) (h2 : env 2 = some (3, .cell 2 3 [])) (hs0 : a0.size = (Value.toSlice (env.val 0)).len.toNat)
    (hc2 : st.cells 2 = some (Value.int false 64 (Value.toBV 64 (st.cell 2)))) :
    (execLoop ⟨program, air_find, args, call, (view_find a0), slots⟩ 6 B env).run st =
      StateT.lift (mapRes enc_find (fun s : Options.findLocals => (Frame.setCell st 2 (some (Value.int false 64 s.local2)))) <$>
        (Zig.loop (Options.find.loop6 a0 (Value.toBV 32 (env.val 1)) (Value.toBV 64 (env.val 4))) Options.find.again6).run { (default : Options.findLocals) with local2 := (Value.toBV 64 (st.cell 2)) }) := by
  subst hB
  have e : (Frame.setCell st 2 (some (Value.int false 64 { (default : Options.findLocals) with local2 := (Value.toBV 64 (st.cell 2)) }.local2))) = st := by
    dsimp only
    rw [Frame.setCell_eq _ _ _ hc2]
  conv => lhs; rw [← e]
  apply StateT.ext; intro m
  rw [lift_map_run]
  exact find_loop6_comm call a0 (Value.toSlice (env.val 0)) hs0 args slots env st (Value.toBV 32 (env.val 1)) (Value.toBV 64 (env.val 4)) h0 h1 h4 h2 { (default : Options.findLocals) with local2 := (Value.toBV 64 (st.cell 2)) } m

/-- `options.find` run with the items of its slices as a view equals the generated definition. -/
theorem find_view (call : Oracle) (p0 : Zig.Slice) (a0 : Array (BitVec 32)) (hs0 : a0.size = p0.len.toNat) (p1 : BitVec 32) (m : Zig.Mem) :
    (execFuncV program call (view_find a0) air_find [Value.slice p0, (Value.int false 32 p1)]).run m =
      (fun v => ((Value.ofOpt (fun x => (Value.int false 64 x)) v), m)) <$> Options.find a0 p1 := by
  conv => rhs; rw [Options.find]
  simp (maxSteps := 2000000) only [air_find_name, air_find_dialect, air_find_body, air_find_types, air_find_layouts, air_find_params, air_find_abiCalls, air_find_ioModel, air_sem, enc_find, policy_find, entry_find, frame_find, source_0, execFuncV, view_find, len_of_size hs0, hs0, find_loop6, Env.val, Frame.cell]
  all_goals repeat (first
    | with_reducible rfl
    | (refine bind_congr_ok _ _ (fun r hr => find_loop6_exits a0 p0 hs0 _ _ _ r hr) ?_
       rintro ⟨e, s⟩ ⟨ha, hk⟩
       cases e <;> simp (config := { failIfUnchanged := false }) (maxSteps := 2000000) only [air_find_name, air_find_dialect, air_find_body, air_find_types, air_find_layouts, air_find_params, air_find_abiCalls, air_find_ioModel, air_sem, enc_find, policy_find, entry_find, frame_find, source_0, execFuncV, view_find, len_of_size hs0, hs0, find_loop6, Env.val, Frame.cell, Exit.again, exitOk] at ha hk ⊢)
    | (refine bind_congr fun _ => ?_)
    | (refine ite_congr rfl (fun _ => ?_) fun _ => ?_)
    | rfl)

/-- `options.find`, called with the items its caller read (`Zig.readSlice`, from `m`): the AIR
semantics has the generated definition's values and errors, and its memory is `m` up to read
entries of the running thread (`UpToReads`). -/
theorem find_step (call : Oracle) (p0 : Zig.Slice) (p1 : BitVec 32) (m : Zig.Mem) (hwf : m.ClockWf)
    (a0 : Array (BitVec 32)) (m0 : Zig.Mem)
    (r0 : ((Zig.readSlice (BitVec 32) 4 p0).run m).run = some (.ok (a0, m0))) :
    RelR (fun p q => p.1 = q.1 ∧ UpToReads m p.2 ∧ q.2 = m)
      ((execFunc program call air_find [Value.slice p0, (Value.int false 32 p1)]).run m)
      ((fun v => ((Value.ofOpt (fun x => (Value.int false 64 x)) v), m)) <$> Options.find a0 p1) := by
  obtain ⟨v0, hs0, -⟩ := holds_of_readSlice (f := air_find) (t := 1) (a := 4)
    (fun x => (Value.int false 32 x)) r0 hwf (fun q al => by simp only [air_sem, source_0])
    (fun size al h => by
      simp only [air_sem, source_0, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      decide)
  rw [← find_view call p0 a0 hs0 p1 m]
  refine execFunc_view program m air_find _ call (view_find a0) viewTy_find
    (by simp only [roBody, Walk.everyBody, Walk.everyInst, Walk.everyCases, roInst, ViewCall.fits, argAt, air_sem, source_0, view_find, viewTy_find,
      List.find?_cons, List.find?_nil, cond_true, cond_false, Option.isSome_some])
    ⟨by simp [Value.noPtr], ?_⟩ policy_find (GlobalsRo.of_noBlocks (by decide) m)
  intro k items idx t hk ha
  simp only [view_find] at hk
  split at hk
  · cases hk
    subst_vars
    rw [show argAt air_find 0 = some (0, 0) from rfl] at ha
    cases ha
    exact ⟨p0, 4, rfl, rfl, v0, by simp [Value.noPtr]⟩
  all_goals cases hk

/-- `options.find` at a caller: when its calls answer as `viewGen`, so does the function. -/
theorem find_call (le : Bool) (call : Oracle)
    (_hcall : ∀ n ∈ ([] : List String), ∀ (m₀ : Zig.Mem) (args : List Value) (m : Zig.Mem), m₀.ClockWf →
      viewReady m₀ n args → UpToReads m₀ m →
      RelLe le (fun p q => p.1 = q.1 ∧ p.1.noPtr = true ∧ UpToReads m₀ p.2 ∧ q.2 = m₀)
        ((call n args).run m) ((viewGen m₀ n args).run m₀)) :
    ∀ (m₀ : Zig.Mem) (args : List Value) (m : Zig.Mem), m₀.ClockWf →
      viewReady m₀ "options.find" args → UpToReads m₀ m →
      RelLe le (fun p q => p.1 = q.1 ∧ p.1.noPtr = true ∧ UpToReads m₀ p.2 ∧ q.2 = m₀)
        ((execFunc program call air_find args).run m) ((viewGen m₀ "options.find" args).run m₀) := by
  intro m₀ args m hwf
  by_cases h : typed_find args = true
  ·
    replace h : argsOk air_find [0, 1] args = true := h
    obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
    obtain ⟨v1, args, rfl, h1, h⟩ := argsOk_cons h
    obtain rfl := argsOk_nil h
    replace h0 : valOk (.ptr "slice" true 1) v0 = true := h0
    rw [valOk_slice h0]
    replace h1 : valOk (.int false 32) v1 = true := h1
    rw [valOk_int h1]
    generalize v0.toSlice = p0
    generalize (v1.toBV 32) = p1
    intro hr hm
    simp only [viewReady] at hr
    obtain ⟨a0, r0⟩ := hr _ rfl
    obtain ⟨m0, l0⟩ := readAt_ok r0
    obtain ⟨v0, hs0, -⟩ := holds_of_readSlice (f := air_find) (t := 1) (a := 4)
      (fun x => (Value.int false 32 x)) l0 hwf (fun q al => by simp only [air_sem, source_0])
      (fun size al h => by
        simp only [air_sem, source_0, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        decide)
    rw [viewGen_find m₀ p0 a0 r0 p1]
    refine RelLe.answer ?_ (by intro v; first | rfl | (cases v <;> rfl))
    rw [← find_view (viewGen m₀) p0 a0 hs0 p1 m₀]
    refine execFunc_viewCalls le program air_find _ call (viewGen m₀) (view_find a0) viewTy_find []
      (by simp only [roBody, Walk.everyBody, Walk.everyInst, Walk.everyCases, roInst, ViewCall.fits, argAt, air_sem, source_0, view_find, viewTy_find,
          List.find?_cons, List.find?_nil, cond_true, cond_false, Option.isSome_some])
      ⟨by simp [Value.noPtr], ?_⟩ policy_find (GlobalsRo.of_noBlocks (by decide) m₀) ?_ hm
    ·
      intro k items idx t hk ha
      simp only [view_find] at hk
      split at hk
      · cases hk
        subst_vars
        rw [show argAt air_find 0 = some (0, 0) from rfl] at ha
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

theorem find_answer : ∀ (m₀ : Zig.Mem) (args : List Value) (m : Zig.Mem), m₀.ClockWf →
      viewReady m₀ "options.find" args → UpToReads m₀ m →
      RelLe false (fun p q => p.1 = q.1 ∧ p.1.noPtr = true ∧ UpToReads m₀ p.2 ∧ q.2 = m₀)
        ((run program "options.find" args).run m) ((viewGen m₀ "options.find" args).run m₀) := by
  intro m₀ args m hwf hr hm
  rw [run_of_lookup lookup_find]
  refine find_call false (run program) ?_ m₀ args m hwf hr hm
  intro n hn; cases hn

/-- The items of `options.findOr`'s slice parameters, by their `arg` instruction. -/
def view_findOr (a0 : Array (BitVec 32)) : InstId → Option (Array Value) :=
  fun k => if k = 0 then some (a0.map (fun x => (Value.int false 32 x))) else none

/-- The item type of each viewed slice. -/
def viewTy_findOr : InstId → TyId :=
  fun k => if k = 0 then 1 else 0

/-- `options.findOr` run with the items of its slices as a view equals the generated definition. -/
theorem findOr_view (m₀ : Zig.Mem) (p0 : Zig.Slice) (a0 : Array (BitVec 32)) (hs0 : a0.size = p0.len.toNat) (r0 : readAt m₀ (Zig.readSlice (BitVec 32) 4 p0) = pure a0) (p1 : BitVec 32) (m : Zig.Mem) :
    (execFuncV program (viewGen m₀) (view_findOr a0) air_findOr [Value.slice p0, (Value.int false 32 p1)]).run m =
      (fun v => ((Value.int false 64 v), m)) <$> Options.findOr a0 p1 := by
  conv => rhs; rw [Options.findOr]
  simp (maxSteps := 2000000) only [air_findOr, air_sem, source_1, callee_0, bound_0, viewGen, typed_find_ok, execFuncV, view_findOr, policy_findOr, entry_findOr, frame_findOr, len_of_size hs0, hs0, r0]

/-- `options.findOr` at a caller: when its calls answer as `viewGen`, so does the function. -/
theorem findOr_call (le : Bool) (call : Oracle)
    (hcall : ∀ n ∈ (["options.find"] : List String), ∀ (m₀ : Zig.Mem) (args : List Value) (m : Zig.Mem), m₀.ClockWf →
      viewReady m₀ n args → UpToReads m₀ m →
      RelLe le (fun p q => p.1 = q.1 ∧ p.1.noPtr = true ∧ UpToReads m₀ p.2 ∧ q.2 = m₀)
        ((call n args).run m) ((viewGen m₀ n args).run m₀)) :
    ∀ (m₀ : Zig.Mem) (args : List Value) (m : Zig.Mem), m₀.ClockWf →
      viewReady m₀ "options.findOr" args → UpToReads m₀ m →
      RelLe le (fun p q => p.1 = q.1 ∧ p.1.noPtr = true ∧ UpToReads m₀ p.2 ∧ q.2 = m₀)
        ((execFunc program call air_findOr args).run m) ((viewGen m₀ "options.findOr" args).run m₀) := by
  intro m₀ args m hwf
  by_cases h : typed_findOr args = true
  ·
    replace h : argsOk air_findOr [0, 1] args = true := h
    obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
    obtain ⟨v1, args, rfl, h1, h⟩ := argsOk_cons h
    obtain rfl := argsOk_nil h
    replace h0 : valOk (.ptr "slice" true 1) v0 = true := h0
    rw [valOk_slice h0]
    replace h1 : valOk (.int false 32) v1 = true := h1
    rw [valOk_int h1]
    generalize v0.toSlice = p0
    generalize (v1.toBV 32) = p1
    intro hr hm
    simp only [viewReady] at hr
    obtain ⟨a0, r0⟩ := hr _ rfl
    obtain ⟨m0, l0⟩ := readAt_ok r0
    obtain ⟨v0, hs0, -⟩ := holds_of_readSlice (f := air_findOr) (t := 1) (a := 4)
      (fun x => (Value.int false 32 x)) l0 hwf (fun q al => by simp only [air_findOr, air_sem, source_1, callee_0, bound_0])
      (fun size al h => by
        simp only [air_findOr, air_sem, source_1, callee_0, bound_0, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        decide)
    rw [viewGen_findOr m₀ p0 a0 r0 p1]
    refine RelLe.answer ?_ (by intro v; first | rfl | (cases v <;> rfl))
    rw [← findOr_view m₀ p0 a0 hs0 r0 p1 m₀]
    refine execFunc_viewCalls le program air_findOr _ call (viewGen m₀) (view_findOr a0) viewTy_findOr [⟨"options.find", [(0, 0)]⟩]
      (by simp only [roBody, Walk.everyBody, Walk.everyInst, Walk.everyCases, roInst, ViewCall.fits, argAt, air_findOr, air_sem, source_1, callee_0, bound_0, view_findOr, viewTy_findOr,
          List.find?_cons, List.find?_nil, cond_true, cond_false, Option.isSome_some, List.any_cons, List.any_nil, Option.any_some])
      ⟨by simp [Value.noPtr], ?_⟩ policy_findOr (GlobalsRo.of_noBlocks (by decide) m₀) ?_ hm
    ·
      intro k items idx t hk ha
      simp only [view_findOr] at hk
      split at hk
      · cases hk
        subst_vars
        rw [show argAt air_findOr 0 = some (0, 0) from rfl] at ha
        cases ha
        exact ⟨p0, 4, rfl, rfl, v0, by simp [Value.noPtr]⟩
      all_goals cases hk
    · intro c hc vs m hs hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · refine hcall "options.find" (by decide) m₀ vs m hwf ?_ hm
        simp only [viewReady]
        exact (fun s h => by
                rw [show vs[0]? = some (Value.slice p0) from hs (0, 0) (by decide)] at h
                cases h; exact ⟨a0, r0⟩)
  · intro _ _
    simp only [viewGen, h, Bool.false_eq_true, ite_false]
    rw [execFunc]
    split
    · exact absurd ‹_› h
    · exact .inr relR_stuck

theorem findOr_answer : ∀ (m₀ : Zig.Mem) (args : List Value) (m : Zig.Mem), m₀.ClockWf →
      viewReady m₀ "options.findOr" args → UpToReads m₀ m →
      RelLe false (fun p q => p.1 = q.1 ∧ p.1.noPtr = true ∧ UpToReads m₀ p.2 ∧ q.2 = m₀)
        ((run program "options.findOr" args).run m) ((viewGen m₀ "options.findOr" args).run m₀) := by
  intro m₀ args m hwf hr hm
  rw [run_of_lookup lookup_findOr]
  refine findOr_call false (run program) ?_ m₀ args m hwf hr hm
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl
  · exact find_answer

/-- `options.findOr`, called with the items its caller read (`Zig.readSlice`, from `m`): the program
has the generated definition's values and errors, and its memory is `m` up to read entries of
the running thread (`UpToReads`). -/
theorem findOr_run (p0 : Zig.Slice) (p1 : BitVec 32) (m : Zig.Mem) (hwf : m.ClockWf)
    (a0 : Array (BitVec 32)) (m0 : Zig.Mem)
    (r0 : ((Zig.readSlice (BitVec 32) 4 p0).run m).run = some (.ok (a0, m0))) :
    RelR (fun p q => p.1 = q.1 ∧ UpToReads m p.2 ∧ q.2 = m)
      ((run program "options.findOr" [Value.slice p0, (Value.int false 32 p1)]).run m)
      ((fun v => ((Value.int false 64 v), m)) <$> Options.findOr a0 p1) := by
  have h := findOr_answer m [Value.slice p0, (Value.int false 32 p1)] m hwf
    (by simp only [viewReady]; exact (fun s h => by cases h; exact ⟨a0, readAt_of_run r0⟩)) (UpToReads.refl m)
  rw [viewGen_findOr m p0 a0 (readAt_of_run r0) p1] at h
  exact relR_mono (relLe_false.1 h) fun _ _ h => ⟨h.1, h.2.2⟩

/-- The items of `options.firstIndexPlusOne`'s slice parameters, by their `arg` instruction. -/
def view_firstIndexPlusOne (a0 : Array (BitVec 32)) : InstId → Option (Array Value) :=
  fun k => if k = 0 then some (a0.map (fun x => (Value.int false 32 x))) else none

/-- The item type of each viewed slice. -/
def viewTy_firstIndexPlusOne : InstId → TyId :=
  fun k => if k = 0 then 1 else 0

/-- `options.firstIndexPlusOne` run with the items of its slices as a view equals the generated definition. -/
theorem firstIndexPlusOne_view (m₀ : Zig.Mem) (p0 : Zig.Slice) (a0 : Array (BitVec 32)) (hs0 : a0.size = p0.len.toNat) (r0 : readAt m₀ (Zig.readSlice (BitVec 32) 4 p0) = pure a0) (p1 : BitVec 32) (m : Zig.Mem) :
    (execFuncV program (viewGen m₀) (view_firstIndexPlusOne a0) air_firstIndexPlusOne [Value.slice p0, (Value.int false 32 p1)]).run m =
      (fun v => ((Value.int false 64 v), m)) <$> Options.firstIndexPlusOne a0 p1 := by
  conv => rhs; rw [Options.firstIndexPlusOne]
  simp (maxSteps := 2000000) only [air_firstIndexPlusOne, air_sem, source_2, callee_0, bound_0, callee_1, viewGen, typed_find_ok, execFuncV, view_firstIndexPlusOne, policy_firstIndexPlusOne, entry_firstIndexPlusOne, frame_firstIndexPlusOne, len_of_size hs0, hs0, r0]

/-- `options.firstIndexPlusOne` at a caller: when its calls answer as `viewGen`, so does the function. -/
theorem firstIndexPlusOne_call (le : Bool) (call : Oracle)
    (hcall : ∀ n ∈ (["options.find"] : List String), ∀ (m₀ : Zig.Mem) (args : List Value) (m : Zig.Mem), m₀.ClockWf →
      viewReady m₀ n args → UpToReads m₀ m →
      RelLe le (fun p q => p.1 = q.1 ∧ p.1.noPtr = true ∧ UpToReads m₀ p.2 ∧ q.2 = m₀)
        ((call n args).run m) ((viewGen m₀ n args).run m₀)) :
    ∀ (m₀ : Zig.Mem) (args : List Value) (m : Zig.Mem), m₀.ClockWf →
      viewReady m₀ "options.firstIndexPlusOne" args → UpToReads m₀ m →
      RelLe le (fun p q => p.1 = q.1 ∧ p.1.noPtr = true ∧ UpToReads m₀ p.2 ∧ q.2 = m₀)
        ((execFunc program call air_firstIndexPlusOne args).run m) ((viewGen m₀ "options.firstIndexPlusOne" args).run m₀) := by
  intro m₀ args m hwf
  by_cases h : typed_firstIndexPlusOne args = true
  ·
    replace h : argsOk air_firstIndexPlusOne [0, 1] args = true := h
    obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
    obtain ⟨v1, args, rfl, h1, h⟩ := argsOk_cons h
    obtain rfl := argsOk_nil h
    replace h0 : valOk (.ptr "slice" true 1) v0 = true := h0
    rw [valOk_slice h0]
    replace h1 : valOk (.int false 32) v1 = true := h1
    rw [valOk_int h1]
    generalize v0.toSlice = p0
    generalize (v1.toBV 32) = p1
    intro hr hm
    simp only [viewReady] at hr
    obtain ⟨a0, r0⟩ := hr _ rfl
    obtain ⟨m0, l0⟩ := readAt_ok r0
    obtain ⟨v0, hs0, -⟩ := holds_of_readSlice (f := air_firstIndexPlusOne) (t := 1) (a := 4)
      (fun x => (Value.int false 32 x)) l0 hwf (fun q al => by simp only [air_firstIndexPlusOne, air_sem, source_2, callee_0, bound_0, callee_1])
      (fun size al h => by
        simp only [air_firstIndexPlusOne, air_sem, source_2, callee_0, bound_0, callee_1, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        decide)
    rw [viewGen_firstIndexPlusOne m₀ p0 a0 r0 p1]
    refine RelLe.answer ?_ (by intro v; first | rfl | (cases v <;> rfl))
    rw [← firstIndexPlusOne_view m₀ p0 a0 hs0 r0 p1 m₀]
    refine execFunc_viewCalls le program air_firstIndexPlusOne _ call (viewGen m₀) (view_firstIndexPlusOne a0) viewTy_firstIndexPlusOne [⟨"options.find", [(0, 0)]⟩]
      (by simp only [roBody, Walk.everyBody, Walk.everyInst, Walk.everyCases, roInst, ViewCall.fits, argAt, air_firstIndexPlusOne, air_sem, source_2, callee_0, bound_0, callee_1, view_firstIndexPlusOne, viewTy_firstIndexPlusOne,
          List.find?_cons, List.find?_nil, cond_true, cond_false, Option.isSome_some, List.any_cons, List.any_nil, Option.any_some])
      ⟨by simp [Value.noPtr], ?_⟩ policy_firstIndexPlusOne (GlobalsRo.of_noBlocks (by decide) m₀) ?_ hm
    ·
      intro k items idx t hk ha
      simp only [view_firstIndexPlusOne] at hk
      split at hk
      · cases hk
        subst_vars
        rw [show argAt air_firstIndexPlusOne 0 = some (0, 0) from rfl] at ha
        cases ha
        exact ⟨p0, 4, rfl, rfl, v0, by simp [Value.noPtr]⟩
      all_goals cases hk
    · intro c hc vs m hs hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      · refine hcall "options.find" (by decide) m₀ vs m hwf ?_ hm
        simp only [viewReady]
        exact (fun s h => by
                rw [show vs[0]? = some (Value.slice p0) from hs (0, 0) (by decide)] at h
                cases h; exact ⟨a0, r0⟩)
  · intro _ _
    simp only [viewGen, h, Bool.false_eq_true, ite_false]
    rw [execFunc]
    split
    · exact absurd ‹_› h
    · exact .inr relR_stuck

theorem firstIndexPlusOne_answer : ∀ (m₀ : Zig.Mem) (args : List Value) (m : Zig.Mem), m₀.ClockWf →
      viewReady m₀ "options.firstIndexPlusOne" args → UpToReads m₀ m →
      RelLe false (fun p q => p.1 = q.1 ∧ p.1.noPtr = true ∧ UpToReads m₀ p.2 ∧ q.2 = m₀)
        ((run program "options.firstIndexPlusOne" args).run m) ((viewGen m₀ "options.firstIndexPlusOne" args).run m₀) := by
  intro m₀ args m hwf hr hm
  rw [run_of_lookup lookup_firstIndexPlusOne]
  refine firstIndexPlusOne_call false (run program) ?_ m₀ args m hwf hr hm
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl
  · exact find_answer

/-- `options.firstIndexPlusOne`, called with the items its caller read (`Zig.readSlice`, from `m`): the program
has the generated definition's values and errors, and its memory is `m` up to read entries of
the running thread (`UpToReads`). -/
theorem firstIndexPlusOne_run (p0 : Zig.Slice) (p1 : BitVec 32) (m : Zig.Mem) (hwf : m.ClockWf)
    (a0 : Array (BitVec 32)) (m0 : Zig.Mem)
    (r0 : ((Zig.readSlice (BitVec 32) 4 p0).run m).run = some (.ok (a0, m0))) :
    RelR (fun p q => p.1 = q.1 ∧ UpToReads m p.2 ∧ q.2 = m)
      ((run program "options.firstIndexPlusOne" [Value.slice p0, (Value.int false 32 p1)]).run m)
      ((fun v => ((Value.int false 64 v), m)) <$> Options.firstIndexPlusOne a0 p1) := by
  have h := firstIndexPlusOne_answer m [Value.slice p0, (Value.int false 32 p1)] m hwf
    (by simp only [viewReady]; exact (fun s h => by cases h; exact ⟨a0, readAt_of_run r0⟩)) (UpToReads.refl m)
  rw [viewGen_firstIndexPlusOne m p0 a0 (readAt_of_run r0) p1] at h
  exact relR_mono (relLe_false.1 h) fun _ _ h => ⟨h.1, h.2.2⟩

/-- The functions certified through a view of their slices, by fully qualified name. -/
def views : Table := [
  "options.find",
  "options.findOr",
  "options.firstIndexPlusOne"]

/-! ## The exported functions

`<f>_raw` is the theorem of `<f>` about the function before every Canon rewrite. By function:

* `options.find` raw: an equality
* `options.findOr` raw: an equality
* `options.firstIndexPlusOne` raw: an equality
-/

/-- `options.find` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_0 : Func :=
  { source_0 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 1, (.arg 1)⟩,
    ⟨2, 3, .alloc⟩,
    ⟨3, 4, (.store (.inst 2) (.int 5 (0 : Int)))⟩,
    ⟨4, 4, (.line 2)⟩,
    ⟨5, 5, (.sliceLen (.inst 0))⟩,
    ⟨6, 4, (.block #[⟨7, 6, (.loop #[⟨8, 5, (.load (.inst 2))⟩,
    ⟨9, 4, (.block #[⟨10, 7, (.bitcast false (.inst 8))⟩,
    ⟨11, 7, (.bitcast false (.inst 5))⟩,
    ⟨12, 8, (.cmp .lt (.inst 10) (.inst 11))⟩,
    ⟨28, 6, (.condBr (.inst 12) #[⟨13, 1, (.sliceElemVal (.inst 0) (.inst 8))⟩,
    ⟨14, 4, (.dbg (some "v") (some (.inst 13)))⟩,
    ⟨15, 4, (.dbg (some "i") (some (.inst 8)))⟩,
    ⟨16, 4, (.line 3)⟩,
    ⟨17, 4, (.block #[⟨18, 8, (.cmp .eq (.inst 13) (.inst 1))⟩,
    ⟨23, 6, (.condBr (.inst 18) #[⟨19, 4, (.line 3)⟩,
    ⟨20, 2, (.wrapOptional (.inst 8))⟩,
    ⟨21, 6, (.ret (.inst 20))⟩] #[⟨22, 6, (.br 17 .void)⟩])⟩])⟩,
    ⟨24, 4, (.line 4)⟩,
    ⟨25, 4, (.dbg none none)⟩,
    ⟨26, 6, (.br 9 .void)⟩] #[⟨27, 6, (.br 6 .void)⟩])⟩])⟩,
    ⟨29, 5, (.arith .add .unchecked (.inst 8) (.int 5 (1 : Int)))⟩,
    ⟨30, 4, (.store (.inst 2) (.inst 29))⟩,
    ⟨31, 6, (.repeat 7)⟩])⟩])⟩,
    ⟨32, 4, (.line 5)⟩,
    ⟨33, 6, (.ret (.optNull 2))⟩] }

/-- `options.findOr` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_1 : Func :=
  { source_1 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 1, (.arg 1)⟩,
    ⟨2, 3, (.line 2)⟩,
    ⟨3, 2, (.block #[⟨4, 3, (.line 2)⟩,
    ⟨5, 4, (.call (.func "options.find" false none) #[(.inst 0), (.inst 1)])⟩,
    ⟨6, 6, (.isNonNull (.inst 5))⟩,
    ⟨12, 7, (.condBr (.inst 6) #[⟨7, 2, (.optPayload (.inst 5))⟩,
    ⟨8, 7, (.br 3 (.inst 7))⟩] #[⟨9, 3, (.line 2)⟩,
    ⟨10, 2, (.sliceLen (.inst 0))⟩,
    ⟨11, 7, (.br 3 (.inst 10))⟩])⟩])⟩,
    ⟨13, 3, (.line 2)⟩,
    ⟨14, 7, (.ret (.inst 3))⟩] }

/-- `options.firstIndexPlusOne` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_2 : Func :=
  { source_2 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 1, (.arg 1)⟩,
    ⟨2, 3, (.line 2)⟩,
    ⟨3, 4, (.call (.func "options.find" false none) #[(.inst 0), (.inst 1)])⟩,
    ⟨4, 3, (.line 2)⟩,
    ⟨5, 6, (.isNonNull (.inst 3))⟩,
    ⟨8, 3, (.block #[⟨9, 7, (.condBr (.inst 5) #[⟨10, 7, (.br 8 .void)⟩] #[⟨6, 7, (.call (.func "debug.FullPanic((function 'defaultPanic')).unwrapNull" true none) #[])⟩,
    ⟨7, 7, .unreach⟩])⟩])⟩,
    ⟨11, 2, (.optPayload (.inst 3))⟩,
    ⟨12, 3, (.line 2)⟩,
    ⟨13, 2, (.arith .add .checked (.inst 11) (.int 2 (1 : Int)))⟩,
    ⟨14, 3, (.line 2)⟩,
    ⟨15, 7, (.ret (.inst 13))⟩] }

/-- The exported program. -/
def rawProgram : Program := { program with funcs := #[raw_0, raw_1, raw_2] }

instance : Models rawProgram := .empty rfl

/-- The two programs differ in the bodies of their functions only. -/
theorem rawShells : program.funcs.toList.map shell = rawProgram.funcs.toList.map shell := rfl

theorem rawAlike : Alike rawProgram program :=
  .of_shells rawShells rfl (.inl rfl)

/-- The steps from `raw_0` to `source_0`. -/
def rawSteps_0 : List Step := [(.rename (.node (.node (.node (.node (.node .nil 0 0 .nil) 1 1 (.node .nil 2 2 .nil)) 3 3 (.node (.node .nil 4 26 .nil) 5 4 (.node .nil 6 5 .nil))) 7 6 (.node (.node (.node .nil 8 7 .nil) 9 8 (.node .nil 10 9 .nil)) 11 10 (.node (.node .nil 12 11 .nil) 13 13 (.node .nil 14 27 (.node .nil 15 28 .nil))))) 16 29 (.node (.node (.node (.node .nil 17 14 .nil) 18 15 (.node .nil 19 30 .nil)) 20 17 (.node (.node .nil 21 18 .nil) 22 19 (.node .nil 23 16 (.node .nil 24 31 .nil)))) 25 32 (.node (.node (.node .nil 26 20 .nil) 27 21 (.node .nil 28 12 .nil)) 29 22 (.node (.node .nil 30 23 .nil) 31 24 (.node .nil 32 33 (.node .nil 33 25 .nil)))))) (.node (.node (.node (.node (.node .nil 0 0 .nil) 1 1 (.node .nil 2 2 .nil)) 3 3 (.node (.node .nil 4 5 .nil) 5 6 (.node .nil 6 7 .nil))) 7 8 (.node (.node (.node .nil 8 9 .nil) 9 10 (.node .nil 10 11 .nil)) 11 12 (.node (.node .nil 12 28 .nil) 13 13 (.node .nil 14 17 (.node .nil 15 18 .nil))))) 16 23 (.node (.node (.node (.node .nil 17 20 .nil) 18 21 (.node .nil 19 22 .nil)) 20 26 (.node (.node .nil 21 27 .nil) 22 29 (.node .nil 23 30 (.node .nil 24 31 .nil)))) 25 33 (.node (.node (.node .nil 26 4 .nil) 27 14 (.node .nil 28 15 .nil)) 29 16 (.node (.node .nil 30 19 .nil) 31 24 (.node .nil 32 25 (.node .nil 33 32 .nil)))))) 34)]

/-- The steps from `raw_1` to `source_1`. -/
def rawSteps_1 : List Step := [(.rename (.node (.node (.node (.node .nil 0 0 .nil) 1 1 (.node .nil 2 11 .nil)) 3 2 (.node (.node .nil 4 12 .nil) 5 3 (.node .nil 6 4 .nil))) 7 6 (.node (.node (.node .nil 8 7 .nil) 9 13 (.node .nil 10 8 .nil)) 11 9 (.node (.node .nil 12 5 .nil) 13 14 (.node .nil 14 10 .nil)))) (.node (.node (.node (.node .nil 0 0 .nil) 1 1 (.node .nil 2 3 .nil)) 3 5 (.node (.node .nil 4 6 .nil) 5 12 (.node .nil 6 7 .nil))) 7 8 (.node (.node (.node .nil 8 10 .nil) 9 11 (.node .nil 10 14 .nil)) 11 2 (.node (.node .nil 12 4 .nil) 13 9 (.node .nil 14 13 .nil)))) 15)]

/-- The steps from `raw_2` to `source_2`. -/
def rawSteps_2 : List Step := [(.rename (.node (.node (.node (.node .nil 0 0 .nil) 1 1 (.node .nil 2 12 .nil)) 3 2 (.node (.node .nil 4 13 .nil) 5 3 (.node .nil 6 7 .nil))) 7 8 (.node (.node (.node .nil 8 4 .nil) 9 5 (.node .nil 10 6 .nil)) 11 9 (.node (.node .nil 12 14 .nil) 13 10 (.node .nil 14 15 (.node .nil 15 11 .nil))))) (.node (.node (.node (.node .nil 0 0 .nil) 1 1 (.node .nil 2 3 .nil)) 3 5 (.node (.node .nil 4 8 .nil) 5 9 (.node .nil 6 10 .nil))) 7 6 (.node (.node (.node .nil 8 7 .nil) 9 11 (.node .nil 10 13 .nil)) 11 15 (.node (.node .nil 12 2 .nil) 13 4 (.node .nil 14 12 (.node .nil 15 14 .nil))))) 16)]

attribute [local cbv_eval] callee_1

set_option maxHeartbeats 920000 in
set_option cbv.maxSteps 1400000 in
set_option maxRecDepth 10500 in
/-- The steps from exported functions to the canonical ones, evaluated, and the names that each calls. -/
theorem raw_steps_0 :
    Walk.everyBody (callsTo false []) source_0.body.toList = true ∧
    Step.chain .eq rawSteps_0 raw_0 = Step.chain .eq [] source_0 ∧
    Walk.everyBody (callsTo false []) raw_0.body.toList = true ∧
    Walk.everyBody (callsTo false ["options.find"]) source_1.body.toList = true ∧
    Step.chain .eq rawSteps_1 raw_1 = Step.chain .eq [] source_1 ∧
    Walk.everyBody (callsTo false ["options.find"]) raw_1.body.toList = true ∧
    Walk.everyBody (callsTo false ["options.find", "debug.FullPanic((function 'defaultPanic')).unwrapNull"]) source_2.body.toList = true ∧
    Step.chain .eq rawSteps_2 raw_2 = Step.chain .eq [] source_2 ∧
    Walk.everyBody (callsTo false ["options.find", "debug.FullPanic((function 'defaultPanic')).unwrapNull"]) raw_2.body.toList = true := by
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
    ⟨0, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_1 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_1
    ⟨1, false, false, false, false, [0], [], [0]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_2 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_2
    ⟨2, false, false, false, false, [0], [], [0, 3]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_all : _root_.Air2Lean.Eval.Rows policies_codes (_root_.Air2Lean.Eval.refs program.funcs) rawProgram.funcs.toList policies_rows :=
  ⟨rawPolicies_row_0, rawPolicies_row_1, rawPolicies_row_2, trivial⟩

theorem rawPolicies : rawProgram.tickPolicies =
    #[("options.find", { loop := false, entry := false, frame := false }),
      ("options.findOr", { loop := false, entry := false, frame := false }),
      ("options.firstIndexPlusOne", { loop := false, entry := false, frame := false })] :=
  _root_.Air2Lean.Eval.tickPolicies_of policies_order rawRefs rawPolicies_all
    (by decide +kernel) (by decide +kernel) rfl policies_table

theorem rawFuncs_names : (rawProgram.funcs.toList.map (·.name)).Nodup := names_of_shells rawShells policies_names

theorem rawLookup_0 : rawProgram.lookup "options.find" = some raw_0 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 0 rfl rfl
theorem rawTick_0 : rawProgram.tickPolicy "options.find" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 0 rfl
theorem rawLookup_1 : rawProgram.lookup "options.findOr" = some raw_1 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 1 rfl rfl
theorem rawTick_1 : rawProgram.tickPolicy "options.findOr" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 1 rfl
theorem rawLookup_2 : rawProgram.lookup "options.firstIndexPlusOne" = some raw_2 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 2 rfl rfl
theorem rawTick_2 : rawProgram.tickPolicy "options.firstIndexPlusOne" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 2 rfl

def rawNames_eq : Table := ["options.find", "options.findOr", "options.firstIndexPlusOne"]

def rawCalled_eq : Table := rawNames_eq

theorem raw_run_eq {n : String} (hn : n ∈ rawNames_eq) (args : List Value) :
    (run rawProgram n args) = (run program n args) :=
  have h : Linked .eq rawProgram program rawNames_eq := ⟨⟨raw_0, source_0, rawLookup_0, lookup_find, raw_bound_0.mono (by decide)⟩, ⟨⟨raw_1, source_1, rawLookup_1, lookup_findOr, raw_bound_1.mono (by decide)⟩, ⟨⟨raw_2, source_2, rawLookup_2, lookup_firstIndexPlusOne, raw_bound_2.mono (by decide)⟩, trivial⟩⟩⟩
  run_linked (r := .eq) (called := rawCalled_eq) h rawAlike (samePolicy_of ⟨rawTick_0.trans tick_find.symm, ⟨rawTick_1.trans tick_findOr.symm, ⟨rawTick_2.trans tick_firstIndexPlusOne.symm, trivial⟩⟩⟩)
    (closed_of_calls ⟨⟨raw_0, false, _, rawLookup_0, raw_steps_0.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_1, false, _, rawLookup_1, raw_steps_0.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_2, false, _, rawLookup_2, raw_steps_0.2.2.2.2.2.2.2.2, .inl rfl, by decide +kernel⟩, trivial⟩⟩⟩)
    (closed_of_calls ⟨⟨source_0, false, _, lookup_find, raw_steps_0.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_1, false, _, lookup_findOr, raw_steps_0.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_2, false, _, lookup_firstIndexPlusOne, raw_steps_0.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, trivial⟩⟩⟩)
    (fun _ h => .inl h) hn args

/-- `options.find`, as exported. -/
theorem find_raw (p0 : Zig.Slice) (p1 : BitVec 32) (m : Zig.Mem) (hwf : m.ClockWf)
    (a0 : Array (BitVec 32)) (m0 : Zig.Mem)
    (r0 : ((Zig.readSlice (BitVec 32) 4 p0).run m).run = some (.ok (a0, m0))) :
    RelR (fun p q => p.1 = q.1 ∧ UpToReads m p.2 ∧ q.2 = m)
      ((run rawProgram "options.find" [Value.slice p0, (Value.int false 32 p1)]).run m)
      ((fun v => ((Value.ofOpt (fun x => (Value.int false 64 x)) v), m)) <$> Options.find a0 p1) := by
  have h : RelR (fun p q => p.1 = q.1 ∧ UpToReads m p.2 ∧ q.2 = m)
      ((run program "options.find" [Value.slice p0, (Value.int false 32 p1)]).run m)
      ((fun v => ((Value.ofOpt (fun x => (Value.int false 64 x)) v), m)) <$> Options.find a0 p1) := by
    rw [run_of_lookup (show program.lookup "options.find" = some source_0 from lookup_find)]
    exact find_step (run program) p0 p1 m hwf a0 m0 r0
  rw [raw_run_eq (n := "options.find") (by decide) [Value.slice p0, (Value.int false 32 p1)]]
  exact h

/-- `options.findOr`, as exported. -/
theorem findOr_raw (p0 : Zig.Slice) (p1 : BitVec 32) (m : Zig.Mem) (hwf : m.ClockWf)
    (a0 : Array (BitVec 32)) (m0 : Zig.Mem)
    (r0 : ((Zig.readSlice (BitVec 32) 4 p0).run m).run = some (.ok (a0, m0))) :
    RelR (fun p q => p.1 = q.1 ∧ UpToReads m p.2 ∧ q.2 = m)
      ((run rawProgram "options.findOr" [Value.slice p0, (Value.int false 32 p1)]).run m)
      ((fun v => ((Value.int false 64 v), m)) <$> Options.findOr a0 p1) := by
  have h : RelR (fun p q => p.1 = q.1 ∧ UpToReads m p.2 ∧ q.2 = m)
      ((run program "options.findOr" [Value.slice p0, (Value.int false 32 p1)]).run m)
      ((fun v => ((Value.int false 64 v), m)) <$> Options.findOr a0 p1) := by
    exact findOr_run p0 p1 m hwf a0 m0 r0
  rw [raw_run_eq (n := "options.findOr") (by decide) [Value.slice p0, (Value.int false 32 p1)]]
  exact h

/-- `options.firstIndexPlusOne`, as exported. -/
theorem firstIndexPlusOne_raw (p0 : Zig.Slice) (p1 : BitVec 32) (m : Zig.Mem) (hwf : m.ClockWf)
    (a0 : Array (BitVec 32)) (m0 : Zig.Mem)
    (r0 : ((Zig.readSlice (BitVec 32) 4 p0).run m).run = some (.ok (a0, m0))) :
    RelR (fun p q => p.1 = q.1 ∧ UpToReads m p.2 ∧ q.2 = m)
      ((run rawProgram "options.firstIndexPlusOne" [Value.slice p0, (Value.int false 32 p1)]).run m)
      ((fun v => ((Value.int false 64 v), m)) <$> Options.firstIndexPlusOne a0 p1) := by
  have h : RelR (fun p q => p.1 = q.1 ∧ UpToReads m p.2 ∧ q.2 = m)
      ((run program "options.firstIndexPlusOne" [Value.slice p0, (Value.int false 32 p1)]).run m)
      ((fun v => ((Value.int false 64 v), m)) <$> Options.firstIndexPlusOne a0 p1) := by
    exact firstIndexPlusOne_run p0 p1 m hwf a0 m0 r0
  rw [raw_run_eq (n := "options.firstIndexPlusOne") (by decide) [Value.slice p0, (Value.int false 32 p1)]]
  exact h

end Options.AirCert
