-- air2lean AIR semantics certificate (docs/air-semantics.md). Generated; do not edit.
import Air2Lean.SemCallers
import Air2Lean.SemLocals
import Air2Lean.CertEquations
import Air2Lean.PolicyTable
import Air2Lean.CertCallees
import Air2Lean.CertAnswers
import Air2Lean.SemStruct
import Air2Lean.SemStored
import Air2Lean.SemVec
import Proofs.Vectors.Gen

set_option linter.unusedSimpArgs false

noncomputable section

namespace Vectors.AirCert

open Air2Lean Air2Lean.Sem

/-! Certified: `vectors.addTo`, `vectors.andLanes`, `vectors.checkedAdd`, `vectors.interleave`, `vectors.maxLane`, `vectors.minLane`, `vectors.orLanes`, `vectors.pick`, `vectors.reverse`, `vectors.sMod`, `vectors.sRem`, `vectors.satAdd`, `vectors.splatAdd`, `vectors.twiceInMem`, `vectors.uDotWrap`, `vectors.uMinLane`, `vectors.vAbs`, `vectors.vBits`, `vectors.vLess`, `vectors.vMinMax`, `vectors.vNarrow`, `vectors.vShift`, `vectors.xorLanes`

Outside the certificate fragment:

* `vectors.fDot`: a parameter that is not an integer, float, bool, vector, enum, error, plain pointer, slice, or a struct, tagged union, optional or error union of these
* `vectors.fMax`: a parameter that is not an integer, float, bool, vector, enum, error, plain pointer, slice, or a struct, tagged union, optional or error union of these
* `vectors.fMin`: a parameter that is not an integer, float, bool, vector, enum, error, plain pointer, slice, or a struct, tagged union, optional or error union of these
* `vectors.vDiv`: inst 2: a vector operand outside the fragment
* `vectors.vMod`: inst 2: a vector operand outside the fragment
* `vectors.vNeg`: inst 1: a vector operand outside the fragment
* `vectors.vOverflow`: inst 2: an overflow builtin on vectors
* `vectors.vToFloat`: a return type that is not an integer, float, bool, vector, enum, error, plain pointer, slice, void, or a struct or tagged union of these, or an optional or error union of one

The Canon rewrites that fired on each function (`Raw.canonicalizeTraced`); a certificate
is over the canonical AIR, so they are trusted (docs/air-semantics.md §Canonicalization), but not
by a theorem about an exported function (`_raw`).
A rewrite is not listed where its actual input and output are natively bound (TRU-02) to a
generic theorem (`CanonCertificate.bound`, whose theorems docs/air-semantics.md
§Canonicalization lists); that binding is per function, and the program-level renaming
stays trusted:

* `vectors.addTo` trusted-Canon: none
* `vectors.andLanes` trusted-Canon: none
* `vectors.checkedAdd` trusted-Canon: none
* `vectors.fDot` trusted-Canon: none
* `vectors.fMax` trusted-Canon: none
* `vectors.fMin` trusted-Canon: none
* `vectors.interleave` trusted-Canon: none
* `vectors.maxLane` trusted-Canon: none
* `vectors.minLane` trusted-Canon: none
* `vectors.orLanes` trusted-Canon: none
* `vectors.pick` trusted-Canon: none
* `vectors.reverse` trusted-Canon: none
* `vectors.sMod` trusted-Canon: none
* `vectors.sRem` trusted-Canon: none
* `vectors.satAdd` trusted-Canon: none
* `vectors.splatAdd` trusted-Canon: none
* `vectors.twiceInMem` trusted-Canon: none
* `vectors.uDotWrap` trusted-Canon: none
* `vectors.uMinLane` trusted-Canon: none
* `vectors.vAbs` trusted-Canon: none
* `vectors.vBits` trusted-Canon: none
* `vectors.vDiv` trusted-Canon: none
* `vectors.vLess` trusted-Canon: none
* `vectors.vMinMax` trusted-Canon: none
* `vectors.vMod` trusted-Canon: none
* `vectors.vNarrow` trusted-Canon: none
* `vectors.vNeg` trusted-Canon: none
* `vectors.vOverflow` trusted-Canon: none
* `vectors.vShift` trusted-Canon: none
* `vectors.vToFloat` trusted-Canon: none
* `vectors.xorLanes` trusted-Canon: none
-/

noncomputable def source_0 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_16_0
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
"vectors.addTo"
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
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
@_root_.Air2Lean.Mode.wrap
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
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.vector
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
@_root_.Bool.false
(@_root_.Option.none
@_root_.Nat)
(@_root_.Option.none
@_root_.Air2Lean.SentinelItem)
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Option.none
@_root_.Nat)
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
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
@_root_.Bool.true
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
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
"vectors.addTo"
(@_root_.Option.some
@_root_.String
"root")
"vectors.addTo"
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
"[\"0.16.0\",\"x86_64-linux.5.10...6.19-gnu.2.31\",\"gnu\",\"x86_64\",[\"64bit\",\"cmov\",\"cx8\",\"fxsr\",\"idivq_to_divl\",\"macrofusion\",\"mmx\",\"nopl\",\"slow_3ops_lea\",\"slow_incdec\",\"sse\",\"sse2\",\"vzeroupper\",\"x87\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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
@_root_.Air2Lean.ZigVersion.v0_16_0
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
"vectors.andLanes"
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(@_root_.Air2Lean.Op.reduce
@_root_.Air2Lean.ReduceOp.and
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
(@_root_.Air2Lean.Ty.vector
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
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
@_root_.Bool.true
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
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
"vectors.andLanes"
(@_root_.Option.some
@_root_.String
"root")
"vectors.andLanes"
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
"andLanes"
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
"[\"0.16.0\",\"x86_64-linux.5.10...6.19-gnu.2.31\",\"gnu\",\"x86_64\",[\"64bit\",\"cmov\",\"cx8\",\"fxsr\",\"idivq_to_divl\",\"macrofusion\",\"mmx\",\"nopl\",\"slow_3ops_lea\",\"slow_incdec\",\"sse\",\"sse2\",\"vzeroupper\",\"x87\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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
@_root_.Air2Lean.ZigVersion.v0_16_0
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
"vectors.checkedAdd"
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
(@_root_.Air2Lean.Ty.vector
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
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
@_root_.Bool.true
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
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
"vectors.checkedAdd"
(@_root_.Option.some
@_root_.String
"root")
"vectors.checkedAdd"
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
"checkedAdd"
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
"[\"0.16.0\",\"x86_64-linux.5.10...6.19-gnu.2.31\",\"gnu\",\"x86_64\",[\"64bit\",\"cmov\",\"cx8\",\"fxsr\",\"idivq_to_divl\",\"macrofusion\",\"mmx\",\"nopl\",\"slow_3ops_lea\",\"slow_incdec\",\"sse\",\"sse2\",\"vzeroupper\",\"x87\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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
@_root_.Air2Lean.ZigVersion.v0_16_0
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
"vectors.fDot"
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
(@_root_.Air2Lean.Op.arith
@_root_.Air2Lean.ArithOp.mul
@_root_.Air2Lean.Mode.unchecked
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.reduce
@_root_.Air2Lean.ReduceOp.add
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
(@_root_.Air2Lean.Ty.vector
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.float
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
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
@_root_.Bool.true
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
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
"vectors.fDot"
(@_root_.Option.some
@_root_.String
"root")
"vectors.fDot"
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
"fDot"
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
"[\"0.16.0\",\"x86_64-linux.5.10...6.19-gnu.2.31\",\"gnu\",\"x86_64\",[\"64bit\",\"cmov\",\"cx8\",\"fxsr\",\"idivq_to_divl\",\"macrofusion\",\"mmx\",\"nopl\",\"slow_3ops_lea\",\"slow_incdec\",\"sse\",\"sse2\",\"vzeroupper\",\"x87\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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
@_root_.Air2Lean.ZigVersion.v0_16_0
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
"vectors.fMax"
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(@_root_.Air2Lean.Op.reduce
@_root_.Air2Lean.ReduceOp.max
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
(@_root_.Air2Lean.Ty.vector
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.float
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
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
@_root_.Bool.true
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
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
"vectors.fMax"
(@_root_.Option.some
@_root_.String
"root")
"vectors.fMax"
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
"fMax"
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
"[\"0.16.0\",\"x86_64-linux.5.10...6.19-gnu.2.31\",\"gnu\",\"x86_64\",[\"64bit\",\"cmov\",\"cx8\",\"fxsr\",\"idivq_to_divl\",\"macrofusion\",\"mmx\",\"nopl\",\"slow_3ops_lea\",\"slow_incdec\",\"sse\",\"sse2\",\"vzeroupper\",\"x87\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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
@_root_.Air2Lean.ZigVersion.v0_16_0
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
"vectors.fMin"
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(@_root_.Air2Lean.Op.reduce
@_root_.Air2Lean.ReduceOp.min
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
(@_root_.Air2Lean.Ty.vector
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.float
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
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
@_root_.Bool.true
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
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
"vectors.fMin"
(@_root_.Option.some
@_root_.String
"root")
"vectors.fMin"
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
"fMin"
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
"[\"0.16.0\",\"x86_64-linux.5.10...6.19-gnu.2.31\",\"gnu\",\"x86_64\",[\"64bit\",\"cmov\",\"cx8\",\"fxsr\",\"idivq_to_divl\",\"macrofusion\",\"mmx\",\"nopl\",\"slow_3ops_lea\",\"slow_incdec\",\"sse\",\"sse2\",\"vzeroupper\",\"x87\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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
@_root_.Air2Lean.ZigVersion.v0_16_0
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
"vectors.interleave"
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
(@_root_.Air2Lean.Op.shuffle
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))))
(@_root_.List.toArray
@_root_.Air2Lean.ShuffleLane
(@_root_.List.cons
@_root_.Air2Lean.ShuffleLane
(@_root_.Air2Lean.ShuffleLane.a
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.List.cons
@_root_.Air2Lean.ShuffleLane
(@_root_.Air2Lean.ShuffleLane.b
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.List.cons
@_root_.Air2Lean.ShuffleLane
(@_root_.Air2Lean.ShuffleLane.a
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
(@_root_.List.cons
@_root_.Air2Lean.ShuffleLane
(@_root_.Air2Lean.ShuffleLane.b
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3))))
(@_root_.List.nil
@_root_.Air2Lean.ShuffleLane))))))))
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
(@_root_.Air2Lean.Ty.vector
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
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
@_root_.Bool.true
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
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
"vectors.interleave"
(@_root_.Option.some
@_root_.String
"root")
"vectors.interleave"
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
"interleave"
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
"[\"0.16.0\",\"x86_64-linux.5.10...6.19-gnu.2.31\",\"gnu\",\"x86_64\",[\"64bit\",\"cmov\",\"cx8\",\"fxsr\",\"idivq_to_divl\",\"macrofusion\",\"mmx\",\"nopl\",\"slow_3ops_lea\",\"slow_incdec\",\"sse\",\"sse2\",\"vzeroupper\",\"x87\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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
@_root_.Air2Lean.ZigVersion.v0_16_0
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
"vectors.maxLane"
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(@_root_.Air2Lean.Op.reduce
@_root_.Air2Lean.ReduceOp.max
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
(@_root_.Air2Lean.Ty.vector
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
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
@_root_.Bool.true
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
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
"vectors.maxLane"
(@_root_.Option.some
@_root_.String
"root")
"vectors.maxLane"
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
"maxLane"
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
"[\"0.16.0\",\"x86_64-linux.5.10...6.19-gnu.2.31\",\"gnu\",\"x86_64\",[\"64bit\",\"cmov\",\"cx8\",\"fxsr\",\"idivq_to_divl\",\"macrofusion\",\"mmx\",\"nopl\",\"slow_3ops_lea\",\"slow_incdec\",\"sse\",\"sse2\",\"vzeroupper\",\"x87\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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

noncomputable def source_8 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_16_0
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
"vectors.minLane"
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(@_root_.Air2Lean.Op.reduce
@_root_.Air2Lean.ReduceOp.min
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
(@_root_.Air2Lean.Ty.vector
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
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
@_root_.Bool.true
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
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
"vectors.minLane"
(@_root_.Option.some
@_root_.String
"root")
"vectors.minLane"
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
"minLane"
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
"[\"0.16.0\",\"x86_64-linux.5.10...6.19-gnu.2.31\",\"gnu\",\"x86_64\",[\"64bit\",\"cmov\",\"cx8\",\"fxsr\",\"idivq_to_divl\",\"macrofusion\",\"mmx\",\"nopl\",\"slow_3ops_lea\",\"slow_incdec\",\"sse\",\"sse2\",\"vzeroupper\",\"x87\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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

noncomputable def source_9 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_16_0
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
"vectors.orLanes"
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(@_root_.Air2Lean.Op.reduce
@_root_.Air2Lean.ReduceOp.or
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
(@_root_.Air2Lean.Ty.vector
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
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
@_root_.Bool.true
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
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
"vectors.orLanes"
(@_root_.Option.some
@_root_.String
"root")
"vectors.orLanes"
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
"orLanes"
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
"[\"0.16.0\",\"x86_64-linux.5.10...6.19-gnu.2.31\",\"gnu\",\"x86_64\",[\"64bit\",\"cmov\",\"cx8\",\"fxsr\",\"idivq_to_divl\",\"macrofusion\",\"mmx\",\"nopl\",\"slow_3ops_lea\",\"slow_incdec\",\"sse\",\"sse2\",\"vzeroupper\",\"x87\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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

noncomputable def source_10 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_16_0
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
"vectors.pick"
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.select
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
(@_root_.Air2Lean.Ty.vector
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.vector
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
@_root_.Bool.true
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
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
@_root_.Bool.true
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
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
"vectors.pick"
(@_root_.Option.some
@_root_.String
"root")
"vectors.pick"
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
"pick"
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
"[\"0.16.0\",\"x86_64-linux.5.10...6.19-gnu.2.31\",\"gnu\",\"x86_64\",[\"64bit\",\"cmov\",\"cx8\",\"fxsr\",\"idivq_to_divl\",\"macrofusion\",\"mmx\",\"nopl\",\"slow_3ops_lea\",\"slow_incdec\",\"sse\",\"sse2\",\"vzeroupper\",\"x87\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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

noncomputable def source_11 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_16_0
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
"vectors.reverse"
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(@_root_.Air2Lean.Op.shuffle
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.Option.none
@_root_.Air2Lean.Val)
(@_root_.List.toArray
@_root_.Air2Lean.ShuffleLane
(@_root_.List.cons
@_root_.Air2Lean.ShuffleLane
(@_root_.Air2Lean.ShuffleLane.a
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3))))
(@_root_.List.cons
@_root_.Air2Lean.ShuffleLane
(@_root_.Air2Lean.ShuffleLane.a
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
(@_root_.List.cons
@_root_.Air2Lean.ShuffleLane
(@_root_.Air2Lean.ShuffleLane.a
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
(@_root_.List.cons
@_root_.Air2Lean.ShuffleLane
(@_root_.Air2Lean.ShuffleLane.a
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.List.nil
@_root_.Air2Lean.ShuffleLane))))))))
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
(@_root_.Air2Lean.Ty.vector
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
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
@_root_.Bool.true
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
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
"vectors.reverse"
(@_root_.Option.some
@_root_.String
"root")
"vectors.reverse"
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
"reverse"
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
"[\"0.16.0\",\"x86_64-linux.5.10...6.19-gnu.2.31\",\"gnu\",\"x86_64\",[\"64bit\",\"cmov\",\"cx8\",\"fxsr\",\"idivq_to_divl\",\"macrofusion\",\"mmx\",\"nopl\",\"slow_3ops_lea\",\"slow_incdec\",\"sse\",\"sse2\",\"vzeroupper\",\"x87\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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

noncomputable def source_12 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_16_0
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
"vectors.sMod"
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.cmp
@_root_.Air2Lean.CmpOp.ne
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"debug.FullPanic((function 'defaultPanic')).divideByZero"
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.div
@_root_.Air2Lean.DivOp.mod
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
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(@_root_.Air2Lean.Ty.int
@_root_.Bool.true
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
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn () noreturn")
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
"vectors.sMod"
(@_root_.Option.some
@_root_.String
"root")
"vectors.sMod"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"debug.FullPanic((function 'defaultPanic')).divideByZero"
(@_root_.Option.some
@_root_.String
"std")
"debug.FullPanic((function 'defaultPanic')).divideByZero"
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
"sMod"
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
"[\"0.16.0\",\"x86_64-linux.5.10...6.19-gnu.2.31\",\"gnu\",\"x86_64\",[\"64bit\",\"cmov\",\"cx8\",\"fxsr\",\"idivq_to_divl\",\"macrofusion\",\"mmx\",\"nopl\",\"slow_3ops_lea\",\"slow_incdec\",\"sse\",\"sse2\",\"vzeroupper\",\"x87\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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

noncomputable def source_13 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_16_0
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
"vectors.sRem"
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.cmp
@_root_.Air2Lean.CmpOp.ne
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"debug.FullPanic((function 'defaultPanic')).divideByZero"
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(@_root_.Air2Lean.Ty.int
@_root_.Bool.true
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
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn () noreturn")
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
"vectors.sRem"
(@_root_.Option.some
@_root_.String
"root")
"vectors.sRem"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"debug.FullPanic((function 'defaultPanic')).divideByZero"
(@_root_.Option.some
@_root_.String
"std")
"debug.FullPanic((function 'defaultPanic')).divideByZero"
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
"sRem"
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
"[\"0.16.0\",\"x86_64-linux.5.10...6.19-gnu.2.31\",\"gnu\",\"x86_64\",[\"64bit\",\"cmov\",\"cx8\",\"fxsr\",\"idivq_to_divl\",\"macrofusion\",\"mmx\",\"nopl\",\"slow_3ops_lea\",\"slow_incdec\",\"sse\",\"sse2\",\"vzeroupper\",\"x87\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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

noncomputable def source_14 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_16_0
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
"vectors.satAdd"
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
(@_root_.Air2Lean.Ty.vector
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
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
@_root_.Bool.true
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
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
"vectors.satAdd"
(@_root_.Option.some
@_root_.String
"root")
"vectors.satAdd"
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
"satAdd"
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
"[\"0.16.0\",\"x86_64-linux.5.10...6.19-gnu.2.31\",\"gnu\",\"x86_64\",[\"64bit\",\"cmov\",\"cx8\",\"fxsr\",\"idivq_to_divl\",\"macrofusion\",\"mmx\",\"nopl\",\"slow_3ops_lea\",\"slow_incdec\",\"sse\",\"sse2\",\"vzeroupper\",\"x87\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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

noncomputable def source_15 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_16_0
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
"vectors.splatAdd"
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
(@_root_.Air2Lean.Op.splat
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"k")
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(@_root_.Air2Lean.Ty.vector
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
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
@_root_.Bool.true
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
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
"vectors.splatAdd"
(@_root_.Option.some
@_root_.String
"root")
"vectors.splatAdd"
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
"splatAdd"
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
"[\"0.16.0\",\"x86_64-linux.5.10...6.19-gnu.2.31\",\"gnu\",\"x86_64\",[\"64bit\",\"cmov\",\"cx8\",\"fxsr\",\"idivq_to_divl\",\"macrofusion\",\"mmx\",\"nopl\",\"slow_3ops_lea\",\"slow_incdec\",\"sse\",\"sse2\",\"vzeroupper\",\"x87\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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

noncomputable def source_16 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_16_0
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
"vectors.twiceInMem"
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
(nat_lit 0)
(@_root_.instOfNatNat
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
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"acc")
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"vectors.addTo"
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
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Ty
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.vector
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn (*@Vector(4, u32), @Vector(4, u32)) void")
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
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
@_root_.Bool.true
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
@_root_.Bool.false
(@_root_.Option.none
@_root_.Nat)
(@_root_.Option.none
@_root_.Air2Lean.SentinelItem)
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Option.none
@_root_.Nat)
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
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
"vectors.twiceInMem"
(@_root_.Option.some
@_root_.String
"root")
"vectors.twiceInMem"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"vectors.addTo"
(@_root_.Option.some
@_root_.String
"root")
"vectors.addTo"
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
"twiceInMem"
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
"[\"0.16.0\",\"x86_64-linux.5.10...6.19-gnu.2.31\",\"gnu\",\"x86_64\",[\"64bit\",\"cmov\",\"cx8\",\"fxsr\",\"idivq_to_divl\",\"macrofusion\",\"mmx\",\"nopl\",\"slow_3ops_lea\",\"slow_incdec\",\"sse\",\"sse2\",\"vzeroupper\",\"x87\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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

noncomputable def source_17 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_16_0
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
"vectors.uDotWrap"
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
(@_root_.Air2Lean.Op.arith
@_root_.Air2Lean.ArithOp.mul
@_root_.Air2Lean.Mode.wrap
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.reduce
@_root_.Air2Lean.ReduceOp.add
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
(@_root_.Air2Lean.Ty.vector
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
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
@_root_.Bool.true
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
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
"vectors.uDotWrap"
(@_root_.Option.some
@_root_.String
"root")
"vectors.uDotWrap"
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
"uDotWrap"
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
"[\"0.16.0\",\"x86_64-linux.5.10...6.19-gnu.2.31\",\"gnu\",\"x86_64\",[\"64bit\",\"cmov\",\"cx8\",\"fxsr\",\"idivq_to_divl\",\"macrofusion\",\"mmx\",\"nopl\",\"slow_3ops_lea\",\"slow_incdec\",\"sse\",\"sse2\",\"vzeroupper\",\"x87\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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

noncomputable def source_18 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_16_0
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
"vectors.uMinLane"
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(@_root_.Air2Lean.Op.reduce
@_root_.Air2Lean.ReduceOp.min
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
(@_root_.Air2Lean.Ty.vector
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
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
@_root_.Bool.true
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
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
"vectors.uMinLane"
(@_root_.Option.some
@_root_.String
"root")
"vectors.uMinLane"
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
"uMinLane"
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
"[\"0.16.0\",\"x86_64-linux.5.10...6.19-gnu.2.31\",\"gnu\",\"x86_64\",[\"64bit\",\"cmov\",\"cx8\",\"fxsr\",\"idivq_to_divl\",\"macrofusion\",\"mmx\",\"nopl\",\"slow_3ops_lea\",\"slow_incdec\",\"sse\",\"sse2\",\"vzeroupper\",\"x87\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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

noncomputable def source_19 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_16_0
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
"vectors.vAbs"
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(@_root_.Air2Lean.Op.abs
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
(@_root_.Air2Lean.Ty.vector
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.vector
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
@_root_.Air2Lean.Ty.noreturn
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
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
@_root_.Bool.true
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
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
@_root_.Bool.true
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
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
"vectors.vAbs"
(@_root_.Option.some
@_root_.String
"root")
"vectors.vAbs"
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
"vAbs"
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
"[\"0.16.0\",\"x86_64-linux.5.10...6.19-gnu.2.31\",\"gnu\",\"x86_64\",[\"64bit\",\"cmov\",\"cx8\",\"fxsr\",\"idivq_to_divl\",\"macrofusion\",\"mmx\",\"nopl\",\"slow_3ops_lea\",\"slow_incdec\",\"sse\",\"sse2\",\"vzeroupper\",\"x87\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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

noncomputable def source_20 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_16_0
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
"vectors.vBits"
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.not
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
(@_root_.Air2Lean.Op.bit
@_root_.Air2Lean.BitOp.and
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.bit
@_root_.Air2Lean.BitOp.or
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
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.bit
@_root_.Air2Lean.BitOp.xor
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Ty
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.vector
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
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
@_root_.Bool.true
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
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
"vectors.vBits"
(@_root_.Option.some
@_root_.String
"root")
"vectors.vBits"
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
"vBits"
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
"[\"0.16.0\",\"x86_64-linux.5.10...6.19-gnu.2.31\",\"gnu\",\"x86_64\",[\"64bit\",\"cmov\",\"cx8\",\"fxsr\",\"idivq_to_divl\",\"macrofusion\",\"mmx\",\"nopl\",\"slow_3ops_lea\",\"slow_incdec\",\"sse\",\"sse2\",\"vzeroupper\",\"x87\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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

noncomputable def source_21 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_16_0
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
"vectors.vDiv"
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.cmp
@_root_.Air2Lean.CmpOp.ne
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))
(@_root_.Air2Lean.Val.agg
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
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
(@_root_.Neg.neg
@_root_.Int
@_root_.Int.instNegInt
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 2147483648)
(@_root_.instOfNat
(nat_lit 2147483648)))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.Neg.neg
@_root_.Int
@_root_.Int.instNegInt
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 2147483648)
(@_root_.instOfNat
(nat_lit 2147483648)))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.Neg.neg
@_root_.Int
@_root_.Int.instNegInt
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 2147483648)
(@_root_.instOfNat
(nat_lit 2147483648)))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.Neg.neg
@_root_.Int
@_root_.Int.instNegInt
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 2147483648)
(@_root_.instOfNat
(nat_lit 2147483648)))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))))))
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
@_root_.Air2Lean.CmpOp.ne
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
(@_root_.Air2Lean.Val.agg
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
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
(@_root_.Neg.neg
@_root_.Int
@_root_.Int.instNegInt
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 1)
(@_root_.instOfNat
(nat_lit 1)))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.Neg.neg
@_root_.Int
@_root_.Int.instNegInt
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 1)
(@_root_.instOfNat
(nat_lit 1)))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.Neg.neg
@_root_.Int
@_root_.Int.instNegInt
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 1)
(@_root_.instOfNat
(nat_lit 1)))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.Neg.neg
@_root_.Int
@_root_.Int.instNegInt
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 1)
(@_root_.instOfNat
(nat_lit 1)))))
(@_root_.List.nil
@_root_.Air2Lean.Val)))))))))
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
(@_root_.Air2Lean.Op.boolOr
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.Air2Lean.Op.reduce
@_root_.Air2Lean.ReduceOp.and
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"debug.FullPanic((function 'defaultPanic')).integerOverflow"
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
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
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
(nat_lit 11)
(@_root_.instOfNatNat
(nat_lit 11)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.cmp
@_root_.Air2Lean.CmpOp.ne
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
(@_root_.Air2Lean.Val.agg
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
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
@_root_.Air2Lean.Val)))))))))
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
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.Air2Lean.Op.reduce
@_root_.Air2Lean.ReduceOp.and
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
(nat_lit 14)
(@_root_.instOfNatNat
(nat_lit 14)))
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
(nat_lit 15)
(@_root_.instOfNatNat
(nat_lit 15)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.br
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 13)
(@_root_.instOfNatNat
(nat_lit 13)))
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"debug.FullPanic((function 'defaultPanic')).divideByZero"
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
(nat_lit 17)
(@_root_.instOfNatNat
(nat_lit 17)))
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
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.div
@_root_.Air2Lean.DivOp.divTrunc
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
(nat_lit 19)
(@_root_.instOfNatNat
(nat_lit 19)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 18)
(@_root_.instOfNatNat
(nat_lit 18))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Ty
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.vector
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
(@_root_.Air2Lean.Ty.vector
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))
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
@_root_.Air2Lean.Ty.bool
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.noreturn
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn () noreturn")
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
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
@_root_.Bool.true
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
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
@_root_.Bool.true
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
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
"vectors.vDiv"
(@_root_.Option.some
@_root_.String
"root")
"vectors.vDiv"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"debug.FullPanic((function 'defaultPanic')).integerOverflow"
(@_root_.Option.some
@_root_.String
"std")
"debug.FullPanic((function 'defaultPanic')).integerOverflow"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"debug.FullPanic((function 'defaultPanic')).divideByZero"
(@_root_.Option.some
@_root_.String
"std")
"debug.FullPanic((function 'defaultPanic')).divideByZero"
(@_root_.Option.none
@_root_.String))
(@_root_.List.nil
@_root_.Air2Lean.Identity.Record)))))
(@_root_.List.toArray
@_root_.Air2Lean.ExternDecl
(@_root_.List.nil
@_root_.Air2Lean.ExternDecl))
(@_root_.Option.some
@_root_.Air2Lean.ExportDecl
(@_root_.Air2Lean.ExportDecl.mk
"vDiv"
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
"[\"0.16.0\",\"x86_64-linux.5.10...6.19-gnu.2.31\",\"gnu\",\"x86_64\",[\"64bit\",\"cmov\",\"cx8\",\"fxsr\",\"idivq_to_divl\",\"macrofusion\",\"mmx\",\"nopl\",\"slow_3ops_lea\",\"slow_incdec\",\"sse\",\"sse2\",\"vzeroupper\",\"x87\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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

noncomputable def source_22 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_16_0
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
"vectors.vLess"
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.cmp
@_root_.Air2Lean.CmpOp.lt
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.select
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
(@_root_.Air2Lean.Ty.vector
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
(@_root_.Air2Lean.Ty.vector
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
(@_root_.Air2Lean.Ty.int
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 32)
(@_root_.instOfNatNat
(nat_lit 32))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.bool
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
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
@_root_.Bool.true
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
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
@_root_.Bool.true
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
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
"vectors.vLess"
(@_root_.Option.some
@_root_.String
"root")
"vectors.vLess"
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
"vLess"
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
"[\"0.16.0\",\"x86_64-linux.5.10...6.19-gnu.2.31\",\"gnu\",\"x86_64\",[\"64bit\",\"cmov\",\"cx8\",\"fxsr\",\"idivq_to_divl\",\"macrofusion\",\"mmx\",\"nopl\",\"slow_3ops_lea\",\"slow_incdec\",\"sse\",\"sse2\",\"vzeroupper\",\"x87\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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

noncomputable def source_23 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_16_0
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
"vectors.vMinMax"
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.minMax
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
(@_root_.Air2Lean.Op.minMax
@_root_.Bool.true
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
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.arith
@_root_.Air2Lean.ArithOp.add
@_root_.Air2Lean.Mode.wrap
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Ty
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.vector
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
@_root_.Air2Lean.Ty.noreturn
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.int
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 32)
(@_root_.instOfNatNat
(nat_lit 32))))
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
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
@_root_.Bool.true
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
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
"vectors.vMinMax"
(@_root_.Option.some
@_root_.String
"root")
"vectors.vMinMax"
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
"vMinMax"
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
"[\"0.16.0\",\"x86_64-linux.5.10...6.19-gnu.2.31\",\"gnu\",\"x86_64\",[\"64bit\",\"cmov\",\"cx8\",\"fxsr\",\"idivq_to_divl\",\"macrofusion\",\"mmx\",\"nopl\",\"slow_3ops_lea\",\"slow_incdec\",\"sse\",\"sse2\",\"vzeroupper\",\"x87\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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

noncomputable def source_24 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_16_0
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
"vectors.vMod"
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
(@_root_.Air2Lean.Op.cmp
@_root_.Air2Lean.CmpOp.ne
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
(@_root_.Air2Lean.Val.agg
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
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
@_root_.Air2Lean.Val)))))))))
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
(@_root_.Air2Lean.Op.reduce
@_root_.Air2Lean.ReduceOp.and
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.call
(@_root_.Air2Lean.Val.func
"debug.FullPanic((function 'defaultPanic')).divideByZero"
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
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.div
@_root_.Air2Lean.DivOp.mod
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
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Ty
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.vector
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
(@_root_.Air2Lean.Ty.vector
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))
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
@_root_.Air2Lean.Ty.bool
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.noreturn
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.other
"fn () noreturn")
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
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
@_root_.Bool.true
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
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
@_root_.Bool.true
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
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
"vectors.vMod"
(@_root_.Option.some
@_root_.String
"root")
"vectors.vMod"
(@_root_.Option.none
@_root_.String))
(@_root_.List.cons
@_root_.Air2Lean.Identity.Record
(@_root_.Air2Lean.Identity.Record.mk
"debug.FullPanic((function 'defaultPanic')).divideByZero"
(@_root_.Option.some
@_root_.String
"std")
"debug.FullPanic((function 'defaultPanic')).divideByZero"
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
"vMod"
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
"[\"0.16.0\",\"x86_64-linux.5.10...6.19-gnu.2.31\",\"gnu\",\"x86_64\",[\"64bit\",\"cmov\",\"cx8\",\"fxsr\",\"idivq_to_divl\",\"macrofusion\",\"mmx\",\"nopl\",\"slow_3ops_lea\",\"slow_incdec\",\"sse\",\"sse2\",\"vzeroupper\",\"x87\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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

noncomputable def source_25 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_16_0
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
"vectors.vNarrow"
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(@_root_.Air2Lean.Op.intCast
@_root_.Bool.true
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
(@_root_.Air2Lean.Ty.vector
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.vector
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
@_root_.Air2Lean.Ty.noreturn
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
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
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
@_root_.Bool.true
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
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
@_root_.Bool.true
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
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
"vectors.vNarrow"
(@_root_.Option.some
@_root_.String
"root")
"vectors.vNarrow"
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
"vNarrow"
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
"[\"0.16.0\",\"x86_64-linux.5.10...6.19-gnu.2.31\",\"gnu\",\"x86_64\",[\"64bit\",\"cmov\",\"cx8\",\"fxsr\",\"idivq_to_divl\",\"macrofusion\",\"mmx\",\"nopl\",\"slow_3ops_lea\",\"slow_incdec\",\"sse\",\"sse2\",\"vzeroupper\",\"x87\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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

noncomputable def source_26 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_16_0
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
"vectors.vNeg"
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
@_root_.Air2Lean.ArithOp.sub
@_root_.Air2Lean.Mode.checked
(@_root_.Air2Lean.Val.agg
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.List.toArray
@_root_.Air2Lean.Val
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 0)
(@_root_.instOfNat
(nat_lit 0))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 0)
(@_root_.instOfNat
(nat_lit 0))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 0)
(@_root_.instOfNat
(nat_lit 0))))
(@_root_.List.cons
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(@_root_.Air2Lean.Ty.vector
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
@_root_.Air2Lean.Ty.void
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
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
@_root_.Bool.true
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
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
"vectors.vNeg"
(@_root_.Option.some
@_root_.String
"root")
"vectors.vNeg"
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
"vNeg"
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
"[\"0.16.0\",\"x86_64-linux.5.10...6.19-gnu.2.31\",\"gnu\",\"x86_64\",[\"64bit\",\"cmov\",\"cx8\",\"fxsr\",\"idivq_to_divl\",\"macrofusion\",\"mmx\",\"nopl\",\"slow_3ops_lea\",\"slow_incdec\",\"sse\",\"sse2\",\"vzeroupper\",\"x87\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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

noncomputable def source_27 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_16_0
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
"vectors.vOverflow"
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.withOverflow
@_root_.Air2Lean.ArithOp.add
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))))))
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
(@_root_.Air2Lean.Op.structFieldVal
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
(@_root_.Air2Lean.Op.structFieldVal
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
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
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.intCast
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
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3))))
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
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst)))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Ty
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.vector
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
(@_root_.Air2Lean.Ty.tuple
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7)))
(@_root_.List.nil
@_root_.Nat)))))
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
@_root_.Bool.true
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))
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
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.vector
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 10)
(@_root_.instOfNatNat
(nat_lit 10))))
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
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.int
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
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
@_root_.Bool.true
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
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
(nat_lit 32)
(@_root_.instOfNatNat
(nat_lit 32))))
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16)))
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
@_root_.Bool.false
(@_root_.Option.none
@_root_.Nat)
(@_root_.Option.none
@_root_.Air2Lean.SentinelItem)
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Option.none
@_root_.Nat)
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
@_root_.Bool.false
(@_root_.Option.none
@_root_.Nat)
(@_root_.Option.none
@_root_.Air2Lean.SentinelItem)
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Option.none
@_root_.Nat)
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
@_root_.Bool.false
(@_root_.Option.none
@_root_.Nat)
(@_root_.Option.none
@_root_.Air2Lean.SentinelItem)
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Option.none
@_root_.Nat)
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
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
@_root_.Bool.true
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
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
"vectors.vOverflow"
(@_root_.Option.some
@_root_.String
"root")
"vectors.vOverflow"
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
"vOverflow"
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
"[\"0.16.0\",\"x86_64-linux.5.10...6.19-gnu.2.31\",\"gnu\",\"x86_64\",[\"64bit\",\"cmov\",\"cx8\",\"fxsr\",\"idivq_to_divl\",\"macrofusion\",\"mmx\",\"nopl\",\"slow_3ops_lea\",\"slow_incdec\",\"sse\",\"sse2\",\"vzeroupper\",\"x87\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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

noncomputable def source_28 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_16_0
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
"vectors.vShift"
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.trunc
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
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"k")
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
(@_root_.Air2Lean.Op.shift
@_root_.Air2Lean.ShiftOp.shl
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
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.shift
@_root_.Air2Lean.ShiftOp.shr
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.bit
@_root_.Air2Lean.BitOp.or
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
(@_root_.Air2Lean.Op.ret
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5))))))
(@_root_.List.nil
@_root_.Air2Lean.Inst))))))))))))))
(@_root_.List.toArray
@_root_.Air2Lean.Ty
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.vector
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
(@_root_.Air2Lean.Ty.vector
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5))))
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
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
@_root_.Bool.true
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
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
@_root_.Bool.true
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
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
"vectors.vShift"
(@_root_.Option.some
@_root_.String
"root")
"vectors.vShift"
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
"vShift"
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
"[\"0.16.0\",\"x86_64-linux.5.10...6.19-gnu.2.31\",\"gnu\",\"x86_64\",[\"64bit\",\"cmov\",\"cx8\",\"fxsr\",\"idivq_to_divl\",\"macrofusion\",\"mmx\",\"nopl\",\"slow_3ops_lea\",\"slow_incdec\",\"sse\",\"sse2\",\"vzeroupper\",\"x87\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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

noncomputable def source_29 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_16_0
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
"vectors.vToFloat"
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(@_root_.Air2Lean.Op.floatFromInt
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
(@_root_.Air2Lean.Ty.vector
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4))))
(@_root_.List.cons
@_root_.Air2Lean.Ty
(@_root_.Air2Lean.Ty.vector
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
@_root_.Air2Lean.Ty.noreturn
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
(@_root_.Air2Lean.Ty.float
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 32)
(@_root_.instOfNatNat
(nat_lit 32))))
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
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
@_root_.Bool.true
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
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
@_root_.Bool.true
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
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
"vectors.vToFloat"
(@_root_.Option.some
@_root_.String
"root")
"vectors.vToFloat"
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
"vToFloat"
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
"[\"0.16.0\",\"x86_64-linux.5.10...6.19-gnu.2.31\",\"gnu\",\"x86_64\",[\"64bit\",\"cmov\",\"cx8\",\"fxsr\",\"idivq_to_divl\",\"macrofusion\",\"mmx\",\"nopl\",\"slow_3ops_lea\",\"slow_incdec\",\"sse\",\"sse2\",\"vzeroupper\",\"x87\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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

noncomputable def source_30 : _root_.Air2Lean.Func :=
(@_root_.Air2Lean.Func.mk
(@_root_.Air2Lean.Dialect.mk
@_root_.Air2Lean.ZigVersion.v0_16_0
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
"vectors.xorLanes"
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
(nat_lit 3)
(@_root_.instOfNatNat
(nat_lit 3)))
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
(@_root_.Air2Lean.Op.reduce
@_root_.Air2Lean.ReduceOp.xor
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
(@_root_.Air2Lean.Ty.vector
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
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
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
(@_root_.Option.some
@_root_.Nat
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 16)
(@_root_.instOfNatNat
(nat_lit 16))))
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
@_root_.Bool.true
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 8)
(@_root_.instOfNatNat
(nat_lit 8)))
(@_root_.Option.none
@_root_.Nat)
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
"vectors.xorLanes"
(@_root_.Option.some
@_root_.String
"root")
"vectors.xorLanes"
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
"xorLanes"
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
"[\"0.16.0\",\"x86_64-linux.5.10...6.19-gnu.2.31\",\"gnu\",\"x86_64\",[\"64bit\",\"cmov\",\"cx8\",\"fxsr\",\"idivq_to_divl\",\"macrofusion\",\"mmx\",\"nopl\",\"slow_3ops_lea\",\"slow_incdec\",\"sse\",\"sse2\",\"vzeroupper\",\"x87\"],\"ReleaseSafe\",\"stage2_llvm\",false,\"static\"]")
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
def program : _root_.Air2Lean.Program := { funcs := #[source_0, source_1, source_2, source_3, source_4, source_5, source_6, source_7, source_8, source_9, source_10, source_11, source_12, source_13, source_14, source_15, source_16, source_17, source_18, source_19, source_20, source_21, source_22, source_23, source_24, source_25, source_26, source_27, source_28, source_29, source_30], models := (@_root_.List.toArray
@_root_.Air2Lean.ModelBinding
(@_root_.List.nil
@_root_.Air2Lean.ModelBinding)) }

/-- The program has no registry model (`Sem.Models`). -/
instance : Models program := .empty rfl

instance : ModelsCongr program := .of_empty rfl

/-- A number for each name that the step policies of `program` read (`Eval.nameCode`). -/
def policies_codes : List Nat :=
  [32768811551688476589755770579, 32768811608781920588559072982, 33725384591692678500320773328, 35015186524517279822334812135, 35663680048315335182142788311, 35991729290678127160790118602, 37598101943136449055109969356, 37937503151094115092778491341, 38576053509059114864653170649, 39212133300484250420425166540, 9326142183639889420234232563757, 9668249028765053318846809728846, 9668577053799795855332856840265, 2163430108113698903307966439614867, 2504998895644693041934878030932918, 561701124484874473073082679435931911, 561701124497405227975052030640737545, 561809228282499294793296420206323007, 638280217931983011246803460106162199, 660428221100119071864610900379990834, 665610006095811309203683658485150211, 142892395210793222747826336541626329969, 144357188992612584413723369338332941405, 159788330511996855706484237795337439610, 164038016008502032128783603657034917482, 164038016008519635293624202688838415248, 165425382536367786222983625557180004467, 43620590419372838553936451493712729524495, 9437899723625754140933702577678594112574486, 9537545589573967282996954254705596095673461, 10276011840145301463833849653627634635554872, 1539374672405726047847639189173228658864711251018073181114291665987122737534676719548715565681933361397876354712220372090920104432686, 27986564913231959266739889792062148947069498888241756329038399757505109956821271781318820996514087416908330030511689508399842303091525128355]

theorem policies_row_0 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_0
    ⟨10, true, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_1 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_1
    ⟨24, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_2 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_2
    ⟨28, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_3 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_3
    ⟨7, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_4 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_4
    ⟨9, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_5 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_5
    ⟨5, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_6 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_6
    ⟨29, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_7 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_7
    ⟨16, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_8 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_8
    ⟨15, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_9 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_9
    ⟨18, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_10 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_10
    ⟨3, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_11 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_11
    ⟨17, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_12 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_12
    ⟨0, false, false, false, false, [], [], [31]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_13 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_13
    ⟨4, false, false, false, false, [], [], [31]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_14 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_14
    ⟨13, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_15 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_15
    ⟨21, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_16 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_16
    ⟨30, true, false, false, false, [10], [], [10]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_17 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_17
    ⟨23, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_18 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_18
    ⟨22, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_19 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_19
    ⟨6, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_20 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_20
    ⟨12, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_21 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_21
    ⟨8, false, false, false, false, [], [], [32, 31]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_22 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_22
    ⟨11, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_23 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_23
    ⟨20, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_24 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_24
    ⟨1, false, false, false, false, [], [], [31]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_25 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_25
    ⟨19, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_26 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_26
    ⟨2, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_27 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_27
    ⟨27, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_28 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_28
    ⟨14, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_29 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_29
    ⟨26, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_30 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_30
    ⟨25, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

/-- The rows of the functions of `program`. -/
def policies_rows : List _root_.Air2Lean.Eval.Fn :=
  [⟨10, true, false, false, false, [], [], []⟩,
    ⟨24, false, false, false, false, [], [], []⟩,
    ⟨28, false, false, false, false, [], [], []⟩,
    ⟨7, false, false, false, false, [], [], []⟩,
    ⟨9, false, false, false, false, [], [], []⟩,
    ⟨5, false, false, false, false, [], [], []⟩,
    ⟨29, false, false, false, false, [], [], []⟩,
    ⟨16, false, false, false, false, [], [], []⟩,
    ⟨15, false, false, false, false, [], [], []⟩,
    ⟨18, false, false, false, false, [], [], []⟩,
    ⟨3, false, false, false, false, [], [], []⟩,
    ⟨17, false, false, false, false, [], [], []⟩,
    ⟨0, false, false, false, false, [], [], [31]⟩,
    ⟨4, false, false, false, false, [], [], [31]⟩,
    ⟨13, false, false, false, false, [], [], []⟩,
    ⟨21, false, false, false, false, [], [], []⟩,
    ⟨30, true, false, false, false, [10], [], [10]⟩,
    ⟨23, false, false, false, false, [], [], []⟩,
    ⟨22, false, false, false, false, [], [], []⟩,
    ⟨6, false, false, false, false, [], [], []⟩,
    ⟨12, false, false, false, false, [], [], []⟩,
    ⟨8, false, false, false, false, [], [], [32, 31]⟩,
    ⟨11, false, false, false, false, [], [], []⟩,
    ⟨20, false, false, false, false, [], [], []⟩,
    ⟨1, false, false, false, false, [], [], [31]⟩,
    ⟨19, false, false, false, false, [], [], []⟩,
    ⟨2, false, false, false, false, [], [], []⟩,
    ⟨27, false, false, false, false, [], [], []⟩,
    ⟨14, false, false, false, false, [], [], []⟩,
    ⟨26, false, false, false, false, [], [], []⟩,
    ⟨25, false, false, false, false, [], [], []⟩]

set_option maxHeartbeats 400000 in
theorem policies_table : _root_.Air2Lean.Eval.policies policies_codes.length policies_rows [] [] =
    [⟨true, false, false⟩,
      ⟨false, false, false⟩,
      ⟨false, false, false⟩,
      ⟨false, false, false⟩,
      ⟨false, false, false⟩,
      ⟨false, false, false⟩,
      ⟨false, false, false⟩,
      ⟨false, false, false⟩,
      ⟨false, false, false⟩,
      ⟨false, false, false⟩,
      ⟨false, false, false⟩,
      ⟨false, false, false⟩,
      ⟨false, false, false⟩,
      ⟨false, false, false⟩,
      ⟨false, false, false⟩,
      ⟨false, false, false⟩,
      ⟨true, false, false⟩,
      ⟨false, false, false⟩,
      ⟨false, false, false⟩,
      ⟨false, false, false⟩,
      ⟨false, false, false⟩,
      ⟨false, false, false⟩,
      ⟨false, false, false⟩,
      ⟨false, false, false⟩,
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
  ⟨policies_row_0, policies_row_1, policies_row_2, policies_row_3, policies_row_4, policies_row_5, policies_row_6, policies_row_7, policies_row_8, policies_row_9, policies_row_10, policies_row_11, policies_row_12, policies_row_13, policies_row_14, policies_row_15, policies_row_16, policies_row_17, policies_row_18, policies_row_19, policies_row_20, policies_row_21, policies_row_22, policies_row_23, policies_row_24, policies_row_25, policies_row_26, policies_row_27, policies_row_28, policies_row_29, policies_row_30, trivial⟩

theorem policies_names : (program.funcs.toList.map (·.name)).Nodup :=
  _root_.Air2Lean.Eval.names_nodup policies_order policies_all (by decide +kernel)

set_option maxHeartbeats 400000 in
theorem policies : program.tickPolicies =
    #[("vectors.addTo", { loop := true, entry := false, frame := false }),
      ("vectors.andLanes", { loop := false, entry := false, frame := false }),
      ("vectors.checkedAdd", { loop := false, entry := false, frame := false }),
      ("vectors.fDot", { loop := false, entry := false, frame := false }),
      ("vectors.fMax", { loop := false, entry := false, frame := false }),
      ("vectors.fMin", { loop := false, entry := false, frame := false }),
      ("vectors.interleave", { loop := false, entry := false, frame := false }),
      ("vectors.maxLane", { loop := false, entry := false, frame := false }),
      ("vectors.minLane", { loop := false, entry := false, frame := false }),
      ("vectors.orLanes", { loop := false, entry := false, frame := false }),
      ("vectors.pick", { loop := false, entry := false, frame := false }),
      ("vectors.reverse", { loop := false, entry := false, frame := false }),
      ("vectors.sMod", { loop := false, entry := false, frame := false }),
      ("vectors.sRem", { loop := false, entry := false, frame := false }),
      ("vectors.satAdd", { loop := false, entry := false, frame := false }),
      ("vectors.splatAdd", { loop := false, entry := false, frame := false }),
      ("vectors.twiceInMem", { loop := true, entry := false, frame := false }),
      ("vectors.uDotWrap", { loop := false, entry := false, frame := false }),
      ("vectors.uMinLane", { loop := false, entry := false, frame := false }),
      ("vectors.vAbs", { loop := false, entry := false, frame := false }),
      ("vectors.vBits", { loop := false, entry := false, frame := false }),
      ("vectors.vDiv", { loop := false, entry := false, frame := false }),
      ("vectors.vLess", { loop := false, entry := false, frame := false }),
      ("vectors.vMinMax", { loop := false, entry := false, frame := false }),
      ("vectors.vMod", { loop := false, entry := false, frame := false }),
      ("vectors.vNarrow", { loop := false, entry := false, frame := false }),
      ("vectors.vNeg", { loop := false, entry := false, frame := false }),
      ("vectors.vOverflow", { loop := false, entry := false, frame := false }),
      ("vectors.vShift", { loop := false, entry := false, frame := false }),
      ("vectors.vToFloat", { loop := false, entry := false, frame := false }),
      ("vectors.xorLanes", { loop := false, entry := false, frame := false })] :=
  _root_.Air2Lean.Eval.tickPolicies_of policies_order rfl policies_all
    (by decide +kernel) (by decide +kernel) rfl policies_table

/-- The decoded canonical AIR of `vectors.addTo` in the original program. -/
def air_addTo : _root_.Air2Lean.Func := source_0

theorem lookup_addTo : program.lookup "vectors.addTo" = some air_addTo :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 0 rfl rfl
theorem tick_addTo : program.tickPolicy "vectors.addTo" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 0 rfl
theorem policy_addTo : program.ticked "vectors.addTo" = true := congrArg _root_.Air2Lean.TickPolicy.loop tick_addTo
theorem entry_addTo : program.entryTicked "vectors.addTo" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_addTo
theorem frame_addTo : program.framed "vectors.addTo" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_addTo

/-- The decoded canonical AIR of `vectors.andLanes` in the original program. -/
def air_andLanes : _root_.Air2Lean.Func := source_1

theorem lookup_andLanes : program.lookup "vectors.andLanes" = some air_andLanes :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 1 rfl rfl
theorem tick_andLanes : program.tickPolicy "vectors.andLanes" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 1 rfl
theorem policy_andLanes : program.ticked "vectors.andLanes" = false := congrArg _root_.Air2Lean.TickPolicy.loop tick_andLanes
theorem entry_andLanes : program.entryTicked "vectors.andLanes" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_andLanes
theorem frame_andLanes : program.framed "vectors.andLanes" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_andLanes

/-- The decoded canonical AIR of `vectors.checkedAdd` in the original program. -/
def air_checkedAdd : _root_.Air2Lean.Func := source_2

theorem lookup_checkedAdd : program.lookup "vectors.checkedAdd" = some air_checkedAdd :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 2 rfl rfl
theorem tick_checkedAdd : program.tickPolicy "vectors.checkedAdd" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 2 rfl
theorem policy_checkedAdd : program.ticked "vectors.checkedAdd" = false := congrArg _root_.Air2Lean.TickPolicy.loop tick_checkedAdd
theorem entry_checkedAdd : program.entryTicked "vectors.checkedAdd" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_checkedAdd
theorem frame_checkedAdd : program.framed "vectors.checkedAdd" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_checkedAdd

/-- The decoded canonical AIR of `vectors.interleave` in the original program. -/
def air_interleave : _root_.Air2Lean.Func := source_6

theorem lookup_interleave : program.lookup "vectors.interleave" = some air_interleave :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 6 rfl rfl
theorem tick_interleave : program.tickPolicy "vectors.interleave" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 6 rfl
theorem policy_interleave : program.ticked "vectors.interleave" = false := congrArg _root_.Air2Lean.TickPolicy.loop tick_interleave
theorem entry_interleave : program.entryTicked "vectors.interleave" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_interleave
theorem frame_interleave : program.framed "vectors.interleave" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_interleave

/-- The decoded canonical AIR of `vectors.maxLane` in the original program. -/
def air_maxLane : _root_.Air2Lean.Func := source_7

theorem lookup_maxLane : program.lookup "vectors.maxLane" = some air_maxLane :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 7 rfl rfl
theorem tick_maxLane : program.tickPolicy "vectors.maxLane" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 7 rfl
theorem policy_maxLane : program.ticked "vectors.maxLane" = false := congrArg _root_.Air2Lean.TickPolicy.loop tick_maxLane
theorem entry_maxLane : program.entryTicked "vectors.maxLane" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_maxLane
theorem frame_maxLane : program.framed "vectors.maxLane" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_maxLane

/-- The decoded canonical AIR of `vectors.minLane` in the original program. -/
def air_minLane : _root_.Air2Lean.Func := source_8

theorem lookup_minLane : program.lookup "vectors.minLane" = some air_minLane :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 8 rfl rfl
theorem tick_minLane : program.tickPolicy "vectors.minLane" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 8 rfl
theorem policy_minLane : program.ticked "vectors.minLane" = false := congrArg _root_.Air2Lean.TickPolicy.loop tick_minLane
theorem entry_minLane : program.entryTicked "vectors.minLane" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_minLane
theorem frame_minLane : program.framed "vectors.minLane" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_minLane

/-- The decoded canonical AIR of `vectors.orLanes` in the original program. -/
def air_orLanes : _root_.Air2Lean.Func := source_9

theorem lookup_orLanes : program.lookup "vectors.orLanes" = some air_orLanes :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 9 rfl rfl
theorem tick_orLanes : program.tickPolicy "vectors.orLanes" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 9 rfl
theorem policy_orLanes : program.ticked "vectors.orLanes" = false := congrArg _root_.Air2Lean.TickPolicy.loop tick_orLanes
theorem entry_orLanes : program.entryTicked "vectors.orLanes" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_orLanes
theorem frame_orLanes : program.framed "vectors.orLanes" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_orLanes

/-- The decoded canonical AIR of `vectors.pick` in the original program. -/
def air_pick : _root_.Air2Lean.Func := source_10

theorem lookup_pick : program.lookup "vectors.pick" = some air_pick :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 10 rfl rfl
theorem tick_pick : program.tickPolicy "vectors.pick" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 10 rfl
theorem policy_pick : program.ticked "vectors.pick" = false := congrArg _root_.Air2Lean.TickPolicy.loop tick_pick
theorem entry_pick : program.entryTicked "vectors.pick" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_pick
theorem frame_pick : program.framed "vectors.pick" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_pick

/-- The decoded canonical AIR of `vectors.reverse` in the original program. -/
def air_reverse : _root_.Air2Lean.Func := source_11

theorem lookup_reverse : program.lookup "vectors.reverse" = some air_reverse :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 11 rfl rfl
theorem tick_reverse : program.tickPolicy "vectors.reverse" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 11 rfl
theorem policy_reverse : program.ticked "vectors.reverse" = false := congrArg _root_.Air2Lean.TickPolicy.loop tick_reverse
theorem entry_reverse : program.entryTicked "vectors.reverse" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_reverse
theorem frame_reverse : program.framed "vectors.reverse" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_reverse

/-- The decoded canonical AIR of `vectors.sMod` in the original program. -/
def air_sMod : _root_.Air2Lean.Func := source_12

theorem lookup_sMod : program.lookup "vectors.sMod" = some air_sMod :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 12 rfl rfl
theorem tick_sMod : program.tickPolicy "vectors.sMod" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 12 rfl
theorem policy_sMod : program.ticked "vectors.sMod" = false := congrArg _root_.Air2Lean.TickPolicy.loop tick_sMod
theorem entry_sMod : program.entryTicked "vectors.sMod" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_sMod
theorem frame_sMod : program.framed "vectors.sMod" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_sMod

/-- The decoded canonical AIR of `vectors.sRem` in the original program. -/
def air_sRem : _root_.Air2Lean.Func := source_13

theorem lookup_sRem : program.lookup "vectors.sRem" = some air_sRem :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 13 rfl rfl
theorem tick_sRem : program.tickPolicy "vectors.sRem" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 13 rfl
theorem policy_sRem : program.ticked "vectors.sRem" = false := congrArg _root_.Air2Lean.TickPolicy.loop tick_sRem
theorem entry_sRem : program.entryTicked "vectors.sRem" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_sRem
theorem frame_sRem : program.framed "vectors.sRem" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_sRem

/-- The decoded canonical AIR of `vectors.satAdd` in the original program. -/
def air_satAdd : _root_.Air2Lean.Func := source_14

theorem lookup_satAdd : program.lookup "vectors.satAdd" = some air_satAdd :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 14 rfl rfl
theorem tick_satAdd : program.tickPolicy "vectors.satAdd" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 14 rfl
theorem policy_satAdd : program.ticked "vectors.satAdd" = false := congrArg _root_.Air2Lean.TickPolicy.loop tick_satAdd
theorem entry_satAdd : program.entryTicked "vectors.satAdd" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_satAdd
theorem frame_satAdd : program.framed "vectors.satAdd" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_satAdd

/-- The decoded canonical AIR of `vectors.splatAdd` in the original program. -/
def air_splatAdd : _root_.Air2Lean.Func := source_15

theorem lookup_splatAdd : program.lookup "vectors.splatAdd" = some air_splatAdd :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 15 rfl rfl
theorem tick_splatAdd : program.tickPolicy "vectors.splatAdd" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 15 rfl
theorem policy_splatAdd : program.ticked "vectors.splatAdd" = false := congrArg _root_.Air2Lean.TickPolicy.loop tick_splatAdd
theorem entry_splatAdd : program.entryTicked "vectors.splatAdd" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_splatAdd
theorem frame_splatAdd : program.framed "vectors.splatAdd" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_splatAdd

/-- The decoded canonical AIR of `vectors.twiceInMem` in the original program. -/
def air_twiceInMem : _root_.Air2Lean.Func := source_16

theorem lookup_twiceInMem : program.lookup "vectors.twiceInMem" = some air_twiceInMem :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 16 rfl rfl
theorem tick_twiceInMem : program.tickPolicy "vectors.twiceInMem" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 16 rfl
theorem policy_twiceInMem : program.ticked "vectors.twiceInMem" = true := congrArg _root_.Air2Lean.TickPolicy.loop tick_twiceInMem
theorem entry_twiceInMem : program.entryTicked "vectors.twiceInMem" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_twiceInMem
theorem frame_twiceInMem : program.framed "vectors.twiceInMem" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_twiceInMem

/-- The decoded canonical AIR of `vectors.uDotWrap` in the original program. -/
def air_uDotWrap : _root_.Air2Lean.Func := source_17

theorem lookup_uDotWrap : program.lookup "vectors.uDotWrap" = some air_uDotWrap :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 17 rfl rfl
theorem tick_uDotWrap : program.tickPolicy "vectors.uDotWrap" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 17 rfl
theorem policy_uDotWrap : program.ticked "vectors.uDotWrap" = false := congrArg _root_.Air2Lean.TickPolicy.loop tick_uDotWrap
theorem entry_uDotWrap : program.entryTicked "vectors.uDotWrap" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_uDotWrap
theorem frame_uDotWrap : program.framed "vectors.uDotWrap" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_uDotWrap

/-- The decoded canonical AIR of `vectors.uMinLane` in the original program. -/
def air_uMinLane : _root_.Air2Lean.Func := source_18

theorem lookup_uMinLane : program.lookup "vectors.uMinLane" = some air_uMinLane :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 18 rfl rfl
theorem tick_uMinLane : program.tickPolicy "vectors.uMinLane" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 18 rfl
theorem policy_uMinLane : program.ticked "vectors.uMinLane" = false := congrArg _root_.Air2Lean.TickPolicy.loop tick_uMinLane
theorem entry_uMinLane : program.entryTicked "vectors.uMinLane" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_uMinLane
theorem frame_uMinLane : program.framed "vectors.uMinLane" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_uMinLane

/-- The decoded canonical AIR of `vectors.vAbs` in the original program. -/
def air_vAbs : _root_.Air2Lean.Func := source_19

theorem lookup_vAbs : program.lookup "vectors.vAbs" = some air_vAbs :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 19 rfl rfl
theorem tick_vAbs : program.tickPolicy "vectors.vAbs" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 19 rfl
theorem policy_vAbs : program.ticked "vectors.vAbs" = false := congrArg _root_.Air2Lean.TickPolicy.loop tick_vAbs
theorem entry_vAbs : program.entryTicked "vectors.vAbs" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_vAbs
theorem frame_vAbs : program.framed "vectors.vAbs" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_vAbs

/-- The decoded canonical AIR of `vectors.vBits` in the original program. -/
def air_vBits : _root_.Air2Lean.Func := source_20

theorem lookup_vBits : program.lookup "vectors.vBits" = some air_vBits :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 20 rfl rfl
theorem tick_vBits : program.tickPolicy "vectors.vBits" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 20 rfl
theorem policy_vBits : program.ticked "vectors.vBits" = false := congrArg _root_.Air2Lean.TickPolicy.loop tick_vBits
theorem entry_vBits : program.entryTicked "vectors.vBits" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_vBits
theorem frame_vBits : program.framed "vectors.vBits" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_vBits

/-- The decoded canonical AIR of `vectors.vLess` in the original program. -/
def air_vLess : _root_.Air2Lean.Func := source_22

theorem lookup_vLess : program.lookup "vectors.vLess" = some air_vLess :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 22 rfl rfl
theorem tick_vLess : program.tickPolicy "vectors.vLess" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 22 rfl
theorem policy_vLess : program.ticked "vectors.vLess" = false := congrArg _root_.Air2Lean.TickPolicy.loop tick_vLess
theorem entry_vLess : program.entryTicked "vectors.vLess" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_vLess
theorem frame_vLess : program.framed "vectors.vLess" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_vLess

/-- The decoded canonical AIR of `vectors.vMinMax` in the original program. -/
def air_vMinMax : _root_.Air2Lean.Func := source_23

theorem lookup_vMinMax : program.lookup "vectors.vMinMax" = some air_vMinMax :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 23 rfl rfl
theorem tick_vMinMax : program.tickPolicy "vectors.vMinMax" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 23 rfl
theorem policy_vMinMax : program.ticked "vectors.vMinMax" = false := congrArg _root_.Air2Lean.TickPolicy.loop tick_vMinMax
theorem entry_vMinMax : program.entryTicked "vectors.vMinMax" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_vMinMax
theorem frame_vMinMax : program.framed "vectors.vMinMax" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_vMinMax

/-- The decoded canonical AIR of `vectors.vNarrow` in the original program. -/
def air_vNarrow : _root_.Air2Lean.Func := source_25

theorem lookup_vNarrow : program.lookup "vectors.vNarrow" = some air_vNarrow :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 25 rfl rfl
theorem tick_vNarrow : program.tickPolicy "vectors.vNarrow" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 25 rfl
theorem policy_vNarrow : program.ticked "vectors.vNarrow" = false := congrArg _root_.Air2Lean.TickPolicy.loop tick_vNarrow
theorem entry_vNarrow : program.entryTicked "vectors.vNarrow" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_vNarrow
theorem frame_vNarrow : program.framed "vectors.vNarrow" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_vNarrow

/-- The decoded canonical AIR of `vectors.vShift` in the original program. -/
def air_vShift : _root_.Air2Lean.Func := source_28

theorem lookup_vShift : program.lookup "vectors.vShift" = some air_vShift :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 28 rfl rfl
theorem tick_vShift : program.tickPolicy "vectors.vShift" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 28 rfl
theorem policy_vShift : program.ticked "vectors.vShift" = false := congrArg _root_.Air2Lean.TickPolicy.loop tick_vShift
theorem entry_vShift : program.entryTicked "vectors.vShift" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_vShift
theorem frame_vShift : program.framed "vectors.vShift" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_vShift

/-- The decoded canonical AIR of `vectors.xorLanes` in the original program. -/
def air_xorLanes : _root_.Air2Lean.Func := source_30

theorem lookup_xorLanes : program.lookup "vectors.xorLanes" = some air_xorLanes :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 30 rfl rfl
theorem tick_xorLanes : program.tickPolicy "vectors.xorLanes" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 30 rfl
theorem policy_xorLanes : program.ticked "vectors.xorLanes" = false := congrArg _root_.Air2Lean.TickPolicy.loop tick_xorLanes
theorem entry_xorLanes : program.entryTicked "vectors.xorLanes" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_xorLanes
theorem frame_xorLanes : program.framed "vectors.xorLanes" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_xorLanes

theorem air_addTo_name : air_addTo.name = "vectors.addTo" := rfl
theorem air_addTo_dialect : air_addTo.dialect = { version := Air2Lean.ZigVersion.v0_16_0, arch := "x86_64", os := "linux", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["64bit", "cmov", "cx8", "fxsr", "idivq_to_divl", "macrofusion", "mmx", "nopl", "slow_3ops_lea", "slow_incdec", "sse", "sse2", "vzeroupper", "x87"], linkLibc := (some false), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_addTo_body : air_addTo.body =
  #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 1, (.arg 1)⟩,
    ⟨6, 2, (.line 2)⟩,
    ⟨2, 1, (.load (.inst 0))⟩,
    ⟨3, 1, (.arith .add .wrap (.inst 2) (.inst 1))⟩,
    ⟨4, 2, (.store (.inst 0) (.inst 3))⟩,
    ⟨5, 3, (.ret .void)⟩] := rfl
theorem air_addTo_types : air_addTo.types = #[(.ptr "one" false 1), (.vector 4 4), .void, .noreturn, (.int false 32)] := rfl
theorem air_addTo_layouts : air_addTo.layouts = #[{ size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 16), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 16), align := (some 16), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := true, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_addTo_params : air_addTo.params = #[0, 1] := rfl
theorem air_addTo_abiCalls : air_addTo.abiCalls = #[] := (rfl)
theorem air_addTo_ioModel : air_addTo.ioModel = .std := rfl
attribute [local air_sem] air_addTo_name air_addTo_dialect air_addTo_body air_addTo_types air_addTo_layouts air_addTo_params air_addTo_abiCalls air_addTo_ioModel

theorem air_addTo_typed1 (n : Nat) : Typed air_addTo (n + 2) 1 (Value.ofVec (n := 4) (Value.int false 32)) (Value.toVec 4 (Value.toBV 32)) :=
  ((Typed.vec (f := air_addTo) (m := n + 1) (t := 1) rfl rfl (Typed.int (f := air_addTo) (n := n + 0) (t := 4) (s := false) (w := 32) rfl)) : _)
theorem air_addTo_stored1 (n : Nat) :
    Stored air_addTo.noBody (n + 2) 1 (Value.ofVec (n := 4) (Value.int false 32)) (inferInstance : Zig.Enc (Zig.Vec (BitVec 32) 4)) :=
  ((Stored.vec (f := air_addTo.noBody) (n := n + 1) (t := 1) (intLane 32) rfl rfl (by decide) (intLane_int false 32)) : _)
theorem air_addTo_load1 (p : Zig.Ptr) (al : Nat) : loadEnc air_addTo 1 p al = (fun v => (Value.ofVec (n := 4) (Value.int false 32)) v) <$> Zig.load (Zig.Vec (BitVec 32) 4) al p :=
  Stored.loadEnc (air_addTo_stored1 4) (encFor_dict rfl rfl rfl) p al
theorem air_addTo_store1 (p : Zig.Ptr) (al : Nat) (w : Value) (h : Encodes (Value.ofVec (n := 4) (Value.int false 32)) (Value.toVec 4 (Value.toBV 32)) w) :
    storeEnc air_addTo (some 1) p al w = Zig.store al p ((Value.toVec 4 (Value.toBV 32)) w) :=
  Stored.storeEnc (air_addTo_stored1 4) (encFor_dict rfl rfl rfl) (air_addTo_typed1 4) p al h
theorem air_addTo_storeUndef1 (p : Zig.Ptr) (al : Nat) : storeUndefEnc air_addTo 1 p al = Zig.storeUndef (Zig.Vec (BitVec 32) 4) al p :=
  Stored.storeUndefEnc (air_addTo_stored1 4) (encFor_dict rfl rfl rfl) p al
attribute [local air_sem ↓] air_addTo_load1 air_addTo_store1 air_addTo_storeUndef1

theorem air_addTo_ok1 (w : Value) (h : Encodes (Value.ofVec (Value.int false 32)) (Value.toVec 4 (Value.toBV 32)) w) : valOkIn air_addTo (air_addTo.types.size + 1) 1 w = true :=
  (air_addTo_typed1 4).ok_of h
def air_addTo_k3 (env : Env) : Zig.Result Value := evalPure air_addTo env ⟨3, 4, (.arith .add .wrap (.inst 0) (.inst 1))⟩
theorem air_addTo_v3 (env : Env) : evalLanes air_addTo env ⟨3, 1, (.arith .add .wrap (.inst 2) (.inst 1))⟩ =
    laneStep 4 [laneOperand air_addTo env 4 (.inst 2), laneOperand air_addTo env 4 (.inst 1)] air_addTo_k3 :=
  evalLanes_step (vs := [(.inst 2), (.inst 1)]) (op' := (.arith .add .wrap (.inst 0) (.inst 1))) (c := 4) rfl rfl
theorem air_addTo_w3 (va : Zig.Vec (BitVec 32) 4) (vb : Zig.Vec (BitVec 32) 4) :
    laneStep 4 [pure (4, va.lanes.toList.map (Value.int false 32)), pure (4, vb.lanes.toList.map (Value.int false 32))] air_addTo_k3 =
      Value.ofVec (Value.int false 32) <$> Zig.Vec.map2M (fun a b => (Value.toBV 32) <$> air_addTo_k3 (laneEnv [(4, [(Value.int false 32) a]), (4, [(Value.int false 32) b])] 0)) va vb :=
  laneStep_map2 (Value.toBV 32) fun a b => by simp only [air_addTo_k3, air_sem]
attribute [local air_sem ↓] air_addTo_ok1
attribute [local air_sem] air_addTo_v3 air_addTo_w3 air_addTo_k3

theorem air_addTo_slots : slotsOf air_addTo = [] := slotsOf_flat 1 (by decide +kernel)
attribute [local air_sem ↓] air_addTo_slots

theorem air_andLanes_name : air_andLanes.name = "vectors.andLanes" := rfl
theorem air_andLanes_dialect : air_andLanes.dialect = { version := Air2Lean.ZigVersion.v0_16_0, arch := "x86_64", os := "linux", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["64bit", "cmov", "cx8", "fxsr", "idivq_to_divl", "macrofusion", "mmx", "nopl", "slow_3ops_lea", "slow_incdec", "sse", "sse2", "vzeroupper", "x87"], linkLibc := (some false), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_andLanes_body : air_andLanes.body =
  #[⟨0, 0, (.arg 0)⟩,
    ⟨3, 2, (.line 2)⟩,
    ⟨1, 1, (.reduce .and (.inst 0))⟩,
    ⟨4, 2, (.line 2)⟩,
    ⟨2, 3, (.ret (.inst 1))⟩] := rfl
theorem air_andLanes_types : air_andLanes.types = #[(.vector 4 1), (.int false 32), .void, .noreturn] := rfl
theorem air_andLanes_layouts : air_andLanes.layouts = #[{ size := (some 16), align := (some 16), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := true, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_andLanes_params : air_andLanes.params = #[0] := rfl
theorem air_andLanes_abiCalls : air_andLanes.abiCalls = #[] := (rfl)
theorem air_andLanes_ioModel : air_andLanes.ioModel = .std := rfl
attribute [local air_sem] air_andLanes_name air_andLanes_dialect air_andLanes_body air_andLanes_types air_andLanes_layouts air_andLanes_params air_andLanes_abiCalls air_andLanes_ioModel


theorem air_andLanes_typed0 (n : Nat) :
    Typed air_andLanes (n + 2) 0 ((Value.ofVec (Value.int false 32)) : Zig.Vec (BitVec 32) 4 → Value) (Value.toVec 4 (Value.toBV 32)) :=
  (Typed.vec (f := air_andLanes) (m := n + 1) (t := 0) rfl rfl (Typed.int (f := air_andLanes) (n := n + 0) (t := 1) (s := false) (w := 32) rfl) : _)
theorem air_andLanes_ok0 (w : Value) (h : Encodes (Value.ofVec (Value.int false 32)) (Value.toVec 4 (Value.toBV 32)) w) : valOkIn air_andLanes (air_andLanes.types.size + 1) 0 w = true :=
  (air_andLanes_typed0 3).ok_of h
attribute [local air_sem ↓] air_andLanes_ok0

theorem air_andLanes_slots : slotsOf air_andLanes = [] := slotsOf_flat 1 (by decide +kernel)
attribute [local air_sem ↓] air_andLanes_slots

theorem air_checkedAdd_name : air_checkedAdd.name = "vectors.checkedAdd" := rfl
theorem air_checkedAdd_dialect : air_checkedAdd.dialect = { version := Air2Lean.ZigVersion.v0_16_0, arch := "x86_64", os := "linux", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["64bit", "cmov", "cx8", "fxsr", "idivq_to_divl", "macrofusion", "mmx", "nopl", "slow_3ops_lea", "slow_incdec", "sse", "sse2", "vzeroupper", "x87"], linkLibc := (some false), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_checkedAdd_body : air_checkedAdd.body =
  #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 0, (.arg 1)⟩,
    ⟨4, 1, (.line 2)⟩,
    ⟨2, 0, (.arith .add .checked (.inst 0) (.inst 1))⟩,
    ⟨5, 1, (.line 2)⟩,
    ⟨3, 2, (.ret (.inst 2))⟩] := rfl
theorem air_checkedAdd_types : air_checkedAdd.types = #[(.vector 4 3), .void, .noreturn, (.int false 32)] := rfl
theorem air_checkedAdd_layouts : air_checkedAdd.layouts = #[{ size := (some 16), align := (some 16), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := true, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_checkedAdd_params : air_checkedAdd.params = #[0, 0] := rfl
theorem air_checkedAdd_abiCalls : air_checkedAdd.abiCalls = #[] := (rfl)
theorem air_checkedAdd_ioModel : air_checkedAdd.ioModel = .std := rfl
attribute [local air_sem] air_checkedAdd_name air_checkedAdd_dialect air_checkedAdd_body air_checkedAdd_types air_checkedAdd_layouts air_checkedAdd_params air_checkedAdd_abiCalls air_checkedAdd_ioModel


theorem air_checkedAdd_typed0 (n : Nat) :
    Typed air_checkedAdd (n + 2) 0 ((Value.ofVec (Value.int false 32)) : Zig.Vec (BitVec 32) 4 → Value) (Value.toVec 4 (Value.toBV 32)) :=
  (Typed.vec (f := air_checkedAdd) (m := n + 1) (t := 0) rfl rfl (Typed.int (f := air_checkedAdd) (n := n + 0) (t := 3) (s := false) (w := 32) rfl) : _)
theorem air_checkedAdd_ok0 (w : Value) (h : Encodes (Value.ofVec (Value.int false 32)) (Value.toVec 4 (Value.toBV 32)) w) : valOkIn air_checkedAdd (air_checkedAdd.types.size + 1) 0 w = true :=
  (air_checkedAdd_typed0 3).ok_of h
def air_checkedAdd_k2 (env : Env) : Zig.Result Value := evalPure air_checkedAdd env ⟨2, 3, (.arith .add .checked (.inst 0) (.inst 1))⟩
theorem air_checkedAdd_v2 (env : Env) : evalLanes air_checkedAdd env ⟨2, 0, (.arith .add .checked (.inst 0) (.inst 1))⟩ =
    laneStep 4 [laneOperand air_checkedAdd env 4 (.inst 0), laneOperand air_checkedAdd env 4 (.inst 1)] air_checkedAdd_k2 :=
  evalLanes_step (vs := [(.inst 0), (.inst 1)]) (op' := (.arith .add .checked (.inst 0) (.inst 1))) (c := 3) rfl rfl
theorem air_checkedAdd_w2 (va : Zig.Vec (BitVec 32) 4) (vb : Zig.Vec (BitVec 32) 4) :
    laneStep 4 [pure (3, va.lanes.toList.map (Value.int false 32)), pure (3, vb.lanes.toList.map (Value.int false 32))] air_checkedAdd_k2 =
      Value.ofVec (Value.int false 32) <$> Zig.Vec.map2M (fun a b => (Value.toBV 32) <$> air_checkedAdd_k2 (laneEnv [(3, [(Value.int false 32) a]), (3, [(Value.int false 32) b])] 0)) va vb :=
  laneStep_map2 (Value.toBV 32) fun a b => by simp only [air_checkedAdd_k2, air_sem]
attribute [local air_sem ↓] air_checkedAdd_ok0
attribute [local air_sem] air_checkedAdd_v2 air_checkedAdd_w2 air_checkedAdd_k2

theorem air_checkedAdd_slots : slotsOf air_checkedAdd = [] := slotsOf_flat 1 (by decide +kernel)
attribute [local air_sem ↓] air_checkedAdd_slots

theorem air_interleave_name : air_interleave.name = "vectors.interleave" := rfl
theorem air_interleave_dialect : air_interleave.dialect = { version := Air2Lean.ZigVersion.v0_16_0, arch := "x86_64", os := "linux", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["64bit", "cmov", "cx8", "fxsr", "idivq_to_divl", "macrofusion", "mmx", "nopl", "slow_3ops_lea", "slow_incdec", "sse", "sse2", "vzeroupper", "x87"], linkLibc := (some false), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_interleave_body : air_interleave.body =
  #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 0, (.arg 1)⟩,
    ⟨4, 1, (.line 2)⟩,
    ⟨2, 0, (.shuffle (.inst 0) (some (.inst 1)) #[.a 0, .b 0, .a 1, .b 3])⟩,
    ⟨5, 1, (.line 2)⟩,
    ⟨3, 2, (.ret (.inst 2))⟩] := rfl
theorem air_interleave_types : air_interleave.types = #[(.vector 4 3), .void, .noreturn, (.int false 32)] := rfl
theorem air_interleave_layouts : air_interleave.layouts = #[{ size := (some 16), align := (some 16), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := true, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_interleave_params : air_interleave.params = #[0, 0] := rfl
theorem air_interleave_abiCalls : air_interleave.abiCalls = #[] := (rfl)
theorem air_interleave_ioModel : air_interleave.ioModel = .std := rfl
attribute [local air_sem] air_interleave_name air_interleave_dialect air_interleave_body air_interleave_types air_interleave_layouts air_interleave_params air_interleave_abiCalls air_interleave_ioModel


theorem air_interleave_typed0 (n : Nat) :
    Typed air_interleave (n + 2) 0 ((Value.ofVec (Value.int false 32)) : Zig.Vec (BitVec 32) 4 → Value) (Value.toVec 4 (Value.toBV 32)) :=
  (Typed.vec (f := air_interleave) (m := n + 1) (t := 0) rfl rfl (Typed.int (f := air_interleave) (n := n + 0) (t := 3) (s := false) (w := 32) rfl) : _)
theorem air_interleave_ok0 (w : Value) (h : Encodes (Value.ofVec (Value.int false 32)) (Value.toVec 4 (Value.toBV 32)) w) : valOkIn air_interleave (air_interleave.types.size + 1) 0 w = true :=
  (air_interleave_typed0 3).ok_of h
attribute [local air_sem ↓] air_interleave_ok0

theorem air_interleave_slots : slotsOf air_interleave = [] := slotsOf_flat 1 (by decide +kernel)
attribute [local air_sem ↓] air_interleave_slots

theorem air_maxLane_name : air_maxLane.name = "vectors.maxLane" := rfl
theorem air_maxLane_dialect : air_maxLane.dialect = { version := Air2Lean.ZigVersion.v0_16_0, arch := "x86_64", os := "linux", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["64bit", "cmov", "cx8", "fxsr", "idivq_to_divl", "macrofusion", "mmx", "nopl", "slow_3ops_lea", "slow_incdec", "sse", "sse2", "vzeroupper", "x87"], linkLibc := (some false), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_maxLane_body : air_maxLane.body =
  #[⟨0, 0, (.arg 0)⟩,
    ⟨3, 2, (.line 2)⟩,
    ⟨1, 1, (.reduce .max (.inst 0))⟩,
    ⟨4, 2, (.line 2)⟩,
    ⟨2, 3, (.ret (.inst 1))⟩] := rfl
theorem air_maxLane_types : air_maxLane.types = #[(.vector 4 1), (.int true 32), .void, .noreturn] := rfl
theorem air_maxLane_layouts : air_maxLane.layouts = #[{ size := (some 16), align := (some 16), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := true, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_maxLane_params : air_maxLane.params = #[0] := rfl
theorem air_maxLane_abiCalls : air_maxLane.abiCalls = #[] := (rfl)
theorem air_maxLane_ioModel : air_maxLane.ioModel = .std := rfl
attribute [local air_sem] air_maxLane_name air_maxLane_dialect air_maxLane_body air_maxLane_types air_maxLane_layouts air_maxLane_params air_maxLane_abiCalls air_maxLane_ioModel


theorem air_maxLane_typed0 (n : Nat) :
    Typed air_maxLane (n + 2) 0 ((Value.ofVec (Value.int true 32)) : Zig.Vec (BitVec 32) 4 → Value) (Value.toVec 4 (Value.toBV 32)) :=
  (Typed.vec (f := air_maxLane) (m := n + 1) (t := 0) rfl rfl (Typed.int (f := air_maxLane) (n := n + 0) (t := 1) (s := true) (w := 32) rfl) : _)
theorem air_maxLane_ok0 (w : Value) (h : Encodes (Value.ofVec (Value.int true 32)) (Value.toVec 4 (Value.toBV 32)) w) : valOkIn air_maxLane (air_maxLane.types.size + 1) 0 w = true :=
  (air_maxLane_typed0 3).ok_of h
attribute [local air_sem ↓] air_maxLane_ok0

theorem air_maxLane_slots : slotsOf air_maxLane = [] := slotsOf_flat 1 (by decide +kernel)
attribute [local air_sem ↓] air_maxLane_slots

theorem air_minLane_name : air_minLane.name = "vectors.minLane" := rfl
theorem air_minLane_dialect : air_minLane.dialect = { version := Air2Lean.ZigVersion.v0_16_0, arch := "x86_64", os := "linux", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["64bit", "cmov", "cx8", "fxsr", "idivq_to_divl", "macrofusion", "mmx", "nopl", "slow_3ops_lea", "slow_incdec", "sse", "sse2", "vzeroupper", "x87"], linkLibc := (some false), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_minLane_body : air_minLane.body =
  #[⟨0, 0, (.arg 0)⟩,
    ⟨3, 2, (.line 2)⟩,
    ⟨1, 1, (.reduce .min (.inst 0))⟩,
    ⟨4, 2, (.line 2)⟩,
    ⟨2, 3, (.ret (.inst 1))⟩] := rfl
theorem air_minLane_types : air_minLane.types = #[(.vector 4 1), (.int true 32), .void, .noreturn] := rfl
theorem air_minLane_layouts : air_minLane.layouts = #[{ size := (some 16), align := (some 16), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := true, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_minLane_params : air_minLane.params = #[0] := rfl
theorem air_minLane_abiCalls : air_minLane.abiCalls = #[] := (rfl)
theorem air_minLane_ioModel : air_minLane.ioModel = .std := rfl
attribute [local air_sem] air_minLane_name air_minLane_dialect air_minLane_body air_minLane_types air_minLane_layouts air_minLane_params air_minLane_abiCalls air_minLane_ioModel


theorem air_minLane_typed0 (n : Nat) :
    Typed air_minLane (n + 2) 0 ((Value.ofVec (Value.int true 32)) : Zig.Vec (BitVec 32) 4 → Value) (Value.toVec 4 (Value.toBV 32)) :=
  (Typed.vec (f := air_minLane) (m := n + 1) (t := 0) rfl rfl (Typed.int (f := air_minLane) (n := n + 0) (t := 1) (s := true) (w := 32) rfl) : _)
theorem air_minLane_ok0 (w : Value) (h : Encodes (Value.ofVec (Value.int true 32)) (Value.toVec 4 (Value.toBV 32)) w) : valOkIn air_minLane (air_minLane.types.size + 1) 0 w = true :=
  (air_minLane_typed0 3).ok_of h
attribute [local air_sem ↓] air_minLane_ok0

theorem air_minLane_slots : slotsOf air_minLane = [] := slotsOf_flat 1 (by decide +kernel)
attribute [local air_sem ↓] air_minLane_slots

theorem air_orLanes_name : air_orLanes.name = "vectors.orLanes" := rfl
theorem air_orLanes_dialect : air_orLanes.dialect = { version := Air2Lean.ZigVersion.v0_16_0, arch := "x86_64", os := "linux", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["64bit", "cmov", "cx8", "fxsr", "idivq_to_divl", "macrofusion", "mmx", "nopl", "slow_3ops_lea", "slow_incdec", "sse", "sse2", "vzeroupper", "x87"], linkLibc := (some false), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_orLanes_body : air_orLanes.body =
  #[⟨0, 0, (.arg 0)⟩,
    ⟨3, 2, (.line 2)⟩,
    ⟨1, 1, (.reduce .or (.inst 0))⟩,
    ⟨4, 2, (.line 2)⟩,
    ⟨2, 3, (.ret (.inst 1))⟩] := rfl
theorem air_orLanes_types : air_orLanes.types = #[(.vector 4 1), (.int false 32), .void, .noreturn] := rfl
theorem air_orLanes_layouts : air_orLanes.layouts = #[{ size := (some 16), align := (some 16), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := true, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_orLanes_params : air_orLanes.params = #[0] := rfl
theorem air_orLanes_abiCalls : air_orLanes.abiCalls = #[] := (rfl)
theorem air_orLanes_ioModel : air_orLanes.ioModel = .std := rfl
attribute [local air_sem] air_orLanes_name air_orLanes_dialect air_orLanes_body air_orLanes_types air_orLanes_layouts air_orLanes_params air_orLanes_abiCalls air_orLanes_ioModel


theorem air_orLanes_typed0 (n : Nat) :
    Typed air_orLanes (n + 2) 0 ((Value.ofVec (Value.int false 32)) : Zig.Vec (BitVec 32) 4 → Value) (Value.toVec 4 (Value.toBV 32)) :=
  (Typed.vec (f := air_orLanes) (m := n + 1) (t := 0) rfl rfl (Typed.int (f := air_orLanes) (n := n + 0) (t := 1) (s := false) (w := 32) rfl) : _)
theorem air_orLanes_ok0 (w : Value) (h : Encodes (Value.ofVec (Value.int false 32)) (Value.toVec 4 (Value.toBV 32)) w) : valOkIn air_orLanes (air_orLanes.types.size + 1) 0 w = true :=
  (air_orLanes_typed0 3).ok_of h
attribute [local air_sem ↓] air_orLanes_ok0

theorem air_orLanes_slots : slotsOf air_orLanes = [] := slotsOf_flat 1 (by decide +kernel)
attribute [local air_sem ↓] air_orLanes_slots

theorem air_pick_name : air_pick.name = "vectors.pick" := rfl
theorem air_pick_dialect : air_pick.dialect = { version := Air2Lean.ZigVersion.v0_16_0, arch := "x86_64", os := "linux", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["64bit", "cmov", "cx8", "fxsr", "idivq_to_divl", "macrofusion", "mmx", "nopl", "slow_3ops_lea", "slow_incdec", "sse", "sse2", "vzeroupper", "x87"], linkLibc := (some false), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_pick_body : air_pick.body =
  #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 1, (.arg 1)⟩,
    ⟨2, 1, (.arg 2)⟩,
    ⟨5, 2, (.line 2)⟩,
    ⟨3, 1, (.select (.inst 0) (.inst 1) (.inst 2))⟩,
    ⟨6, 2, (.line 2)⟩,
    ⟨4, 3, (.ret (.inst 3))⟩] := rfl
theorem air_pick_types : air_pick.types = #[(.vector 4 4), (.vector 4 5), .void, .noreturn, .bool, (.int false 32)] := rfl
theorem air_pick_layouts : air_pick.layouts = #[{ size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := true, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 16), align := (some 16), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := true, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_pick_params : air_pick.params = #[0, 1, 1] := rfl
theorem air_pick_abiCalls : air_pick.abiCalls = #[] := (rfl)
theorem air_pick_ioModel : air_pick.ioModel = .std := rfl
attribute [local air_sem] air_pick_name air_pick_dialect air_pick_body air_pick_types air_pick_layouts air_pick_params air_pick_abiCalls air_pick_ioModel


theorem air_pick_typed0 (n : Nat) :
    Typed air_pick (n + 2) 0 ((Value.ofVec Value.bool) : Zig.Vec (Bool) 4 → Value) (Value.toVec 4 Value.toBool) :=
  (Typed.vec (f := air_pick) (m := n + 1) (t := 0) rfl rfl (Typed.bool (f := air_pick) (n := n + 0) (t := 4) rfl) : _)
theorem air_pick_ok0 (w : Value) (h : Encodes (Value.ofVec Value.bool) (Value.toVec 4 Value.toBool) w) : valOkIn air_pick (air_pick.types.size + 1) 0 w = true :=
  (air_pick_typed0 5).ok_of h
theorem air_pick_typed1 (n : Nat) :
    Typed air_pick (n + 2) 1 ((Value.ofVec (Value.int false 32)) : Zig.Vec (BitVec 32) 4 → Value) (Value.toVec 4 (Value.toBV 32)) :=
  (Typed.vec (f := air_pick) (m := n + 1) (t := 1) rfl rfl (Typed.int (f := air_pick) (n := n + 0) (t := 5) (s := false) (w := 32) rfl) : _)
theorem air_pick_ok1 (w : Value) (h : Encodes (Value.ofVec (Value.int false 32)) (Value.toVec 4 (Value.toBV 32)) w) : valOkIn air_pick (air_pick.types.size + 1) 1 w = true :=
  (air_pick_typed1 5).ok_of h
attribute [local air_sem ↓] air_pick_ok0 air_pick_ok1

theorem air_pick_slots : slotsOf air_pick = [] := slotsOf_flat 1 (by decide +kernel)
attribute [local air_sem ↓] air_pick_slots

theorem air_reverse_name : air_reverse.name = "vectors.reverse" := rfl
theorem air_reverse_dialect : air_reverse.dialect = { version := Air2Lean.ZigVersion.v0_16_0, arch := "x86_64", os := "linux", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["64bit", "cmov", "cx8", "fxsr", "idivq_to_divl", "macrofusion", "mmx", "nopl", "slow_3ops_lea", "slow_incdec", "sse", "sse2", "vzeroupper", "x87"], linkLibc := (some false), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_reverse_body : air_reverse.body =
  #[⟨0, 0, (.arg 0)⟩,
    ⟨3, 1, (.line 2)⟩,
    ⟨1, 0, (.shuffle (.inst 0) none #[.a 3, .a 2, .a 1, .a 0])⟩,
    ⟨4, 1, (.line 2)⟩,
    ⟨2, 2, (.ret (.inst 1))⟩] := rfl
theorem air_reverse_types : air_reverse.types = #[(.vector 4 3), .void, .noreturn, (.int false 32)] := rfl
theorem air_reverse_layouts : air_reverse.layouts = #[{ size := (some 16), align := (some 16), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := true, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_reverse_params : air_reverse.params = #[0] := rfl
theorem air_reverse_abiCalls : air_reverse.abiCalls = #[] := (rfl)
theorem air_reverse_ioModel : air_reverse.ioModel = .std := rfl
attribute [local air_sem] air_reverse_name air_reverse_dialect air_reverse_body air_reverse_types air_reverse_layouts air_reverse_params air_reverse_abiCalls air_reverse_ioModel


theorem air_reverse_typed0 (n : Nat) :
    Typed air_reverse (n + 2) 0 ((Value.ofVec (Value.int false 32)) : Zig.Vec (BitVec 32) 4 → Value) (Value.toVec 4 (Value.toBV 32)) :=
  (Typed.vec (f := air_reverse) (m := n + 1) (t := 0) rfl rfl (Typed.int (f := air_reverse) (n := n + 0) (t := 3) (s := false) (w := 32) rfl) : _)
theorem air_reverse_ok0 (w : Value) (h : Encodes (Value.ofVec (Value.int false 32)) (Value.toVec 4 (Value.toBV 32)) w) : valOkIn air_reverse (air_reverse.types.size + 1) 0 w = true :=
  (air_reverse_typed0 3).ok_of h
attribute [local air_sem ↓] air_reverse_ok0

theorem air_reverse_slots : slotsOf air_reverse = [] := slotsOf_flat 1 (by decide +kernel)
attribute [local air_sem ↓] air_reverse_slots

theorem air_sMod_slots : slotsOf air_sMod = [] := slotsOf_flat 3 (by decide +kernel)
attribute [local air_sem ↓] air_sMod_slots

theorem air_sRem_slots : slotsOf air_sRem = [] := slotsOf_flat 3 (by decide +kernel)
attribute [local air_sem ↓] air_sRem_slots

theorem air_satAdd_name : air_satAdd.name = "vectors.satAdd" := rfl
theorem air_satAdd_dialect : air_satAdd.dialect = { version := Air2Lean.ZigVersion.v0_16_0, arch := "x86_64", os := "linux", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["64bit", "cmov", "cx8", "fxsr", "idivq_to_divl", "macrofusion", "mmx", "nopl", "slow_3ops_lea", "slow_incdec", "sse", "sse2", "vzeroupper", "x87"], linkLibc := (some false), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_satAdd_body : air_satAdd.body =
  #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 0, (.arg 1)⟩,
    ⟨4, 1, (.line 2)⟩,
    ⟨2, 0, (.arith .add .sat (.inst 0) (.inst 1))⟩,
    ⟨5, 1, (.line 2)⟩,
    ⟨3, 2, (.ret (.inst 2))⟩] := rfl
theorem air_satAdd_types : air_satAdd.types = #[(.vector 4 3), .void, .noreturn, (.int false 32)] := rfl
theorem air_satAdd_layouts : air_satAdd.layouts = #[{ size := (some 16), align := (some 16), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := true, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_satAdd_params : air_satAdd.params = #[0, 0] := rfl
theorem air_satAdd_abiCalls : air_satAdd.abiCalls = #[] := (rfl)
theorem air_satAdd_ioModel : air_satAdd.ioModel = .std := rfl
attribute [local air_sem] air_satAdd_name air_satAdd_dialect air_satAdd_body air_satAdd_types air_satAdd_layouts air_satAdd_params air_satAdd_abiCalls air_satAdd_ioModel


theorem air_satAdd_typed0 (n : Nat) :
    Typed air_satAdd (n + 2) 0 ((Value.ofVec (Value.int false 32)) : Zig.Vec (BitVec 32) 4 → Value) (Value.toVec 4 (Value.toBV 32)) :=
  (Typed.vec (f := air_satAdd) (m := n + 1) (t := 0) rfl rfl (Typed.int (f := air_satAdd) (n := n + 0) (t := 3) (s := false) (w := 32) rfl) : _)
theorem air_satAdd_ok0 (w : Value) (h : Encodes (Value.ofVec (Value.int false 32)) (Value.toVec 4 (Value.toBV 32)) w) : valOkIn air_satAdd (air_satAdd.types.size + 1) 0 w = true :=
  (air_satAdd_typed0 3).ok_of h
def air_satAdd_k2 (env : Env) : Zig.Result Value := evalPure air_satAdd env ⟨2, 3, (.arith .add .sat (.inst 0) (.inst 1))⟩
theorem air_satAdd_v2 (env : Env) : evalLanes air_satAdd env ⟨2, 0, (.arith .add .sat (.inst 0) (.inst 1))⟩ =
    laneStep 4 [laneOperand air_satAdd env 4 (.inst 0), laneOperand air_satAdd env 4 (.inst 1)] air_satAdd_k2 :=
  evalLanes_step (vs := [(.inst 0), (.inst 1)]) (op' := (.arith .add .sat (.inst 0) (.inst 1))) (c := 3) rfl rfl
theorem air_satAdd_w2 (va : Zig.Vec (BitVec 32) 4) (vb : Zig.Vec (BitVec 32) 4) :
    laneStep 4 [pure (3, va.lanes.toList.map (Value.int false 32)), pure (3, vb.lanes.toList.map (Value.int false 32))] air_satAdd_k2 =
      Value.ofVec (Value.int false 32) <$> Zig.Vec.map2M (fun a b => (Value.toBV 32) <$> air_satAdd_k2 (laneEnv [(3, [(Value.int false 32) a]), (3, [(Value.int false 32) b])] 0)) va vb :=
  laneStep_map2 (Value.toBV 32) fun a b => by simp only [air_satAdd_k2, air_sem]
attribute [local air_sem ↓] air_satAdd_ok0
attribute [local air_sem] air_satAdd_v2 air_satAdd_w2 air_satAdd_k2

theorem air_satAdd_slots : slotsOf air_satAdd = [] := slotsOf_flat 1 (by decide +kernel)
attribute [local air_sem ↓] air_satAdd_slots

theorem air_splatAdd_name : air_splatAdd.name = "vectors.splatAdd" := rfl
theorem air_splatAdd_dialect : air_splatAdd.dialect = { version := Air2Lean.ZigVersion.v0_16_0, arch := "x86_64", os := "linux", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["64bit", "cmov", "cx8", "fxsr", "idivq_to_divl", "macrofusion", "mmx", "nopl", "slow_3ops_lea", "slow_incdec", "sse", "sse2", "vzeroupper", "x87"], linkLibc := (some false), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_splatAdd_body : air_splatAdd.body =
  #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 1, (.arg 1)⟩,
    ⟨5, 2, (.line 2)⟩,
    ⟨2, 0, (.splat (.inst 1))⟩,
    ⟨6, 2, (.dbg (some "k") (some (.inst 2)))⟩,
    ⟨7, 2, (.line 3)⟩,
    ⟨3, 0, (.arith .add .wrap (.inst 0) (.inst 2))⟩,
    ⟨8, 2, (.line 3)⟩,
    ⟨4, 3, (.ret (.inst 3))⟩] := rfl
theorem air_splatAdd_types : air_splatAdd.types = #[(.vector 4 1), (.int false 32), .void, .noreturn] := rfl
theorem air_splatAdd_layouts : air_splatAdd.layouts = #[{ size := (some 16), align := (some 16), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := true, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_splatAdd_params : air_splatAdd.params = #[0, 1] := rfl
theorem air_splatAdd_abiCalls : air_splatAdd.abiCalls = #[] := (rfl)
theorem air_splatAdd_ioModel : air_splatAdd.ioModel = .std := rfl
attribute [local air_sem] air_splatAdd_name air_splatAdd_dialect air_splatAdd_body air_splatAdd_types air_splatAdd_layouts air_splatAdd_params air_splatAdd_abiCalls air_splatAdd_ioModel


theorem air_splatAdd_typed0 (n : Nat) :
    Typed air_splatAdd (n + 2) 0 ((Value.ofVec (Value.int false 32)) : Zig.Vec (BitVec 32) 4 → Value) (Value.toVec 4 (Value.toBV 32)) :=
  (Typed.vec (f := air_splatAdd) (m := n + 1) (t := 0) rfl rfl (Typed.int (f := air_splatAdd) (n := n + 0) (t := 1) (s := false) (w := 32) rfl) : _)
theorem air_splatAdd_ok0 (w : Value) (h : Encodes (Value.ofVec (Value.int false 32)) (Value.toVec 4 (Value.toBV 32)) w) : valOkIn air_splatAdd (air_splatAdd.types.size + 1) 0 w = true :=
  (air_splatAdd_typed0 3).ok_of h
def air_splatAdd_k3 (env : Env) : Zig.Result Value := evalPure air_splatAdd env ⟨3, 1, (.arith .add .wrap (.inst 0) (.inst 1))⟩
theorem air_splatAdd_v3 (env : Env) : evalLanes air_splatAdd env ⟨3, 0, (.arith .add .wrap (.inst 0) (.inst 2))⟩ =
    laneStep 4 [laneOperand air_splatAdd env 4 (.inst 0), laneOperand air_splatAdd env 4 (.inst 2)] air_splatAdd_k3 :=
  evalLanes_step (vs := [(.inst 0), (.inst 2)]) (op' := (.arith .add .wrap (.inst 0) (.inst 1))) (c := 1) rfl rfl
theorem air_splatAdd_w3 (va : Zig.Vec (BitVec 32) 4) (vb : Zig.Vec (BitVec 32) 4) :
    laneStep 4 [pure (1, va.lanes.toList.map (Value.int false 32)), pure (1, vb.lanes.toList.map (Value.int false 32))] air_splatAdd_k3 =
      Value.ofVec (Value.int false 32) <$> Zig.Vec.map2M (fun a b => (Value.toBV 32) <$> air_splatAdd_k3 (laneEnv [(1, [(Value.int false 32) a]), (1, [(Value.int false 32) b])] 0)) va vb :=
  laneStep_map2 (Value.toBV 32) fun a b => by simp only [air_splatAdd_k3, air_sem]
attribute [local air_sem ↓] air_splatAdd_ok0
attribute [local air_sem] air_splatAdd_v3 air_splatAdd_w3 air_splatAdd_k3

theorem air_splatAdd_slots : slotsOf air_splatAdd = [] := slotsOf_flat 1 (by decide +kernel)
attribute [local air_sem ↓] air_splatAdd_slots

theorem air_twiceInMem_name : air_twiceInMem.name = "vectors.twiceInMem" := rfl
theorem air_twiceInMem_dialect : air_twiceInMem.dialect = { version := Air2Lean.ZigVersion.v0_16_0, arch := "x86_64", os := "linux", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["64bit", "cmov", "cx8", "fxsr", "idivq_to_divl", "macrofusion", "mmx", "nopl", "slow_3ops_lea", "slow_incdec", "sse", "sse2", "vzeroupper", "x87"], linkLibc := (some false), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_twiceInMem_body : air_twiceInMem.body =
  #[⟨0, 0, (.arg 0)⟩,
    ⟨6, 1, (.line 2)⟩,
    ⟨1, 2, .alloc⟩,
    ⟨2, 1, (.store (.inst 1) (.inst 0))⟩,
    ⟨7, 1, (.dbg (some "acc") (some (.inst 1)))⟩,
    ⟨8, 1, (.line 3)⟩,
    ⟨3, 1, (.call (.func "vectors.addTo" false none) #[(.inst 1), (.inst 0)])⟩,
    ⟨9, 1, (.line 4)⟩,
    ⟨4, 0, (.load (.inst 1))⟩,
    ⟨10, 1, (.line 4)⟩,
    ⟨5, 4, (.ret (.inst 4))⟩] := rfl
theorem air_twiceInMem_types : air_twiceInMem.types = #[(.vector 4 5), .void, (.ptr "one" false 0), (.other "fn (*@Vector(4, u32), @Vector(4, u32)) void"), .noreturn, (.int false 32)] := rfl
theorem air_twiceInMem_layouts : air_twiceInMem.layouts = #[{ size := (some 16), align := (some 16), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := true, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 16), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_twiceInMem_params : air_twiceInMem.params = #[0] := rfl
theorem air_twiceInMem_abiCalls : air_twiceInMem.abiCalls = #[] := (rfl)
theorem air_twiceInMem_ioModel : air_twiceInMem.ioModel = .std := rfl
attribute [local air_sem] air_twiceInMem_name air_twiceInMem_dialect air_twiceInMem_body air_twiceInMem_types air_twiceInMem_layouts air_twiceInMem_params air_twiceInMem_abiCalls air_twiceInMem_ioModel

theorem air_twiceInMem_typed0 (n : Nat) : Typed air_twiceInMem (n + 2) 0 (Value.ofVec (n := 4) (Value.int false 32)) (Value.toVec 4 (Value.toBV 32)) :=
  ((Typed.vec (f := air_twiceInMem) (m := n + 1) (t := 0) rfl rfl (Typed.int (f := air_twiceInMem) (n := n + 0) (t := 5) (s := false) (w := 32) rfl)) : _)
theorem air_twiceInMem_stored0 (n : Nat) :
    Stored air_twiceInMem.noBody (n + 2) 0 (Value.ofVec (n := 4) (Value.int false 32)) (inferInstance : Zig.Enc (Zig.Vec (BitVec 32) 4)) :=
  ((Stored.vec (f := air_twiceInMem.noBody) (n := n + 1) (t := 0) (intLane 32) rfl rfl (by decide) (intLane_int false 32)) : _)
theorem air_twiceInMem_load0 (p : Zig.Ptr) (al : Nat) : loadEnc air_twiceInMem 0 p al = (fun v => (Value.ofVec (n := 4) (Value.int false 32)) v) <$> Zig.load (Zig.Vec (BitVec 32) 4) al p :=
  Stored.loadEnc (air_twiceInMem_stored0 5) (encFor_dict rfl rfl rfl) p al
theorem air_twiceInMem_store0 (p : Zig.Ptr) (al : Nat) (w : Value) (h : Encodes (Value.ofVec (n := 4) (Value.int false 32)) (Value.toVec 4 (Value.toBV 32)) w) :
    storeEnc air_twiceInMem (some 0) p al w = Zig.store al p ((Value.toVec 4 (Value.toBV 32)) w) :=
  Stored.storeEnc (air_twiceInMem_stored0 5) (encFor_dict rfl rfl rfl) (air_twiceInMem_typed0 5) p al h
theorem air_twiceInMem_storeUndef0 (p : Zig.Ptr) (al : Nat) : storeUndefEnc air_twiceInMem 0 p al = Zig.storeUndef (Zig.Vec (BitVec 32) 4) al p :=
  Stored.storeUndefEnc (air_twiceInMem_stored0 5) (encFor_dict rfl rfl rfl) p al
attribute [local air_sem ↓] air_twiceInMem_load0 air_twiceInMem_store0 air_twiceInMem_storeUndef0

theorem air_twiceInMem_ok0 (w : Value) (h : Encodes (Value.ofVec (Value.int false 32)) (Value.toVec 4 (Value.toBV 32)) w) : valOkIn air_twiceInMem (air_twiceInMem.types.size + 1) 0 w = true :=
  (air_twiceInMem_typed0 5).ok_of h
attribute [local air_sem ↓] air_twiceInMem_ok0

theorem air_twiceInMem_slots : slotsOf air_twiceInMem = [(1, 16, 16)] := slotsOf_flat 1 (by decide +kernel)
theorem air_twiceInMem_reg1 : regAlloc air_twiceInMem 1 2 = false := regAlloc_flat 1 (by decide +kernel)
theorem air_twiceInMem_copy1 : copyAlloc air_twiceInMem 1 2 = false := copyAlloc_flat 1 (by decide +kernel)
attribute [local air_sem ↓] air_twiceInMem_slots air_twiceInMem_reg1 air_twiceInMem_copy1
attribute [local air_sem] air_twiceInMem_reg1 air_twiceInMem_copy1

theorem air_uDotWrap_name : air_uDotWrap.name = "vectors.uDotWrap" := rfl
theorem air_uDotWrap_dialect : air_uDotWrap.dialect = { version := Air2Lean.ZigVersion.v0_16_0, arch := "x86_64", os := "linux", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["64bit", "cmov", "cx8", "fxsr", "idivq_to_divl", "macrofusion", "mmx", "nopl", "slow_3ops_lea", "slow_incdec", "sse", "sse2", "vzeroupper", "x87"], linkLibc := (some false), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_uDotWrap_body : air_uDotWrap.body =
  #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 0, (.arg 1)⟩,
    ⟨5, 2, (.line 2)⟩,
    ⟨2, 0, (.arith .mul .wrap (.inst 0) (.inst 1))⟩,
    ⟨3, 1, (.reduce .add (.inst 2))⟩,
    ⟨6, 2, (.line 2)⟩,
    ⟨4, 3, (.ret (.inst 3))⟩] := rfl
theorem air_uDotWrap_types : air_uDotWrap.types = #[(.vector 4 1), (.int false 32), .void, .noreturn] := rfl
theorem air_uDotWrap_layouts : air_uDotWrap.layouts = #[{ size := (some 16), align := (some 16), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := true, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_uDotWrap_params : air_uDotWrap.params = #[0, 0] := rfl
theorem air_uDotWrap_abiCalls : air_uDotWrap.abiCalls = #[] := (rfl)
theorem air_uDotWrap_ioModel : air_uDotWrap.ioModel = .std := rfl
attribute [local air_sem] air_uDotWrap_name air_uDotWrap_dialect air_uDotWrap_body air_uDotWrap_types air_uDotWrap_layouts air_uDotWrap_params air_uDotWrap_abiCalls air_uDotWrap_ioModel


theorem air_uDotWrap_typed0 (n : Nat) :
    Typed air_uDotWrap (n + 2) 0 ((Value.ofVec (Value.int false 32)) : Zig.Vec (BitVec 32) 4 → Value) (Value.toVec 4 (Value.toBV 32)) :=
  (Typed.vec (f := air_uDotWrap) (m := n + 1) (t := 0) rfl rfl (Typed.int (f := air_uDotWrap) (n := n + 0) (t := 1) (s := false) (w := 32) rfl) : _)
theorem air_uDotWrap_ok0 (w : Value) (h : Encodes (Value.ofVec (Value.int false 32)) (Value.toVec 4 (Value.toBV 32)) w) : valOkIn air_uDotWrap (air_uDotWrap.types.size + 1) 0 w = true :=
  (air_uDotWrap_typed0 3).ok_of h
def air_uDotWrap_k2 (env : Env) : Zig.Result Value := evalPure air_uDotWrap env ⟨2, 1, (.arith .mul .wrap (.inst 0) (.inst 1))⟩
theorem air_uDotWrap_v2 (env : Env) : evalLanes air_uDotWrap env ⟨2, 0, (.arith .mul .wrap (.inst 0) (.inst 1))⟩ =
    laneStep 4 [laneOperand air_uDotWrap env 4 (.inst 0), laneOperand air_uDotWrap env 4 (.inst 1)] air_uDotWrap_k2 :=
  evalLanes_step (vs := [(.inst 0), (.inst 1)]) (op' := (.arith .mul .wrap (.inst 0) (.inst 1))) (c := 1) rfl rfl
theorem air_uDotWrap_w2 (va : Zig.Vec (BitVec 32) 4) (vb : Zig.Vec (BitVec 32) 4) :
    laneStep 4 [pure (1, va.lanes.toList.map (Value.int false 32)), pure (1, vb.lanes.toList.map (Value.int false 32))] air_uDotWrap_k2 =
      Value.ofVec (Value.int false 32) <$> Zig.Vec.map2M (fun a b => (Value.toBV 32) <$> air_uDotWrap_k2 (laneEnv [(1, [(Value.int false 32) a]), (1, [(Value.int false 32) b])] 0)) va vb :=
  laneStep_map2 (Value.toBV 32) fun a b => by simp only [air_uDotWrap_k2, air_sem]
attribute [local air_sem ↓] air_uDotWrap_ok0
attribute [local air_sem] air_uDotWrap_v2 air_uDotWrap_w2 air_uDotWrap_k2

theorem air_uDotWrap_slots : slotsOf air_uDotWrap = [] := slotsOf_flat 1 (by decide +kernel)
attribute [local air_sem ↓] air_uDotWrap_slots

theorem air_uMinLane_name : air_uMinLane.name = "vectors.uMinLane" := rfl
theorem air_uMinLane_dialect : air_uMinLane.dialect = { version := Air2Lean.ZigVersion.v0_16_0, arch := "x86_64", os := "linux", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["64bit", "cmov", "cx8", "fxsr", "idivq_to_divl", "macrofusion", "mmx", "nopl", "slow_3ops_lea", "slow_incdec", "sse", "sse2", "vzeroupper", "x87"], linkLibc := (some false), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_uMinLane_body : air_uMinLane.body =
  #[⟨0, 0, (.arg 0)⟩,
    ⟨3, 2, (.line 2)⟩,
    ⟨1, 1, (.reduce .min (.inst 0))⟩,
    ⟨4, 2, (.line 2)⟩,
    ⟨2, 3, (.ret (.inst 1))⟩] := rfl
theorem air_uMinLane_types : air_uMinLane.types = #[(.vector 4 1), (.int false 32), .void, .noreturn] := rfl
theorem air_uMinLane_layouts : air_uMinLane.layouts = #[{ size := (some 16), align := (some 16), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := true, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_uMinLane_params : air_uMinLane.params = #[0] := rfl
theorem air_uMinLane_abiCalls : air_uMinLane.abiCalls = #[] := (rfl)
theorem air_uMinLane_ioModel : air_uMinLane.ioModel = .std := rfl
attribute [local air_sem] air_uMinLane_name air_uMinLane_dialect air_uMinLane_body air_uMinLane_types air_uMinLane_layouts air_uMinLane_params air_uMinLane_abiCalls air_uMinLane_ioModel


theorem air_uMinLane_typed0 (n : Nat) :
    Typed air_uMinLane (n + 2) 0 ((Value.ofVec (Value.int false 32)) : Zig.Vec (BitVec 32) 4 → Value) (Value.toVec 4 (Value.toBV 32)) :=
  (Typed.vec (f := air_uMinLane) (m := n + 1) (t := 0) rfl rfl (Typed.int (f := air_uMinLane) (n := n + 0) (t := 1) (s := false) (w := 32) rfl) : _)
theorem air_uMinLane_ok0 (w : Value) (h : Encodes (Value.ofVec (Value.int false 32)) (Value.toVec 4 (Value.toBV 32)) w) : valOkIn air_uMinLane (air_uMinLane.types.size + 1) 0 w = true :=
  (air_uMinLane_typed0 3).ok_of h
attribute [local air_sem ↓] air_uMinLane_ok0

theorem air_uMinLane_slots : slotsOf air_uMinLane = [] := slotsOf_flat 1 (by decide +kernel)
attribute [local air_sem ↓] air_uMinLane_slots

theorem air_vAbs_name : air_vAbs.name = "vectors.vAbs" := rfl
theorem air_vAbs_dialect : air_vAbs.dialect = { version := Air2Lean.ZigVersion.v0_16_0, arch := "x86_64", os := "linux", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["64bit", "cmov", "cx8", "fxsr", "idivq_to_divl", "macrofusion", "mmx", "nopl", "slow_3ops_lea", "slow_incdec", "sse", "sse2", "vzeroupper", "x87"], linkLibc := (some false), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_vAbs_body : air_vAbs.body =
  #[⟨0, 0, (.arg 0)⟩,
    ⟨3, 2, (.line 2)⟩,
    ⟨1, 1, (.abs (.inst 0))⟩,
    ⟨4, 2, (.line 2)⟩,
    ⟨2, 3, (.ret (.inst 1))⟩] := rfl
theorem air_vAbs_types : air_vAbs.types = #[(.vector 4 4), (.vector 4 5), .void, .noreturn, (.int true 32), (.int false 32)] := rfl
theorem air_vAbs_layouts : air_vAbs.layouts = #[{ size := (some 16), align := (some 16), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := true, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 16), align := (some 16), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := true, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_vAbs_params : air_vAbs.params = #[0] := rfl
theorem air_vAbs_abiCalls : air_vAbs.abiCalls = #[] := (rfl)
theorem air_vAbs_ioModel : air_vAbs.ioModel = .std := rfl
attribute [local air_sem] air_vAbs_name air_vAbs_dialect air_vAbs_body air_vAbs_types air_vAbs_layouts air_vAbs_params air_vAbs_abiCalls air_vAbs_ioModel


theorem air_vAbs_typed0 (n : Nat) :
    Typed air_vAbs (n + 2) 0 ((Value.ofVec (Value.int true 32)) : Zig.Vec (BitVec 32) 4 → Value) (Value.toVec 4 (Value.toBV 32)) :=
  (Typed.vec (f := air_vAbs) (m := n + 1) (t := 0) rfl rfl (Typed.int (f := air_vAbs) (n := n + 0) (t := 4) (s := true) (w := 32) rfl) : _)
theorem air_vAbs_ok0 (w : Value) (h : Encodes (Value.ofVec (Value.int true 32)) (Value.toVec 4 (Value.toBV 32)) w) : valOkIn air_vAbs (air_vAbs.types.size + 1) 0 w = true :=
  (air_vAbs_typed0 5).ok_of h
def air_vAbs_k1 (env : Env) : Zig.Result Value := evalPure air_vAbs env ⟨1, 5, (.abs (.inst 0))⟩
theorem air_vAbs_v1 (env : Env) : evalLanes air_vAbs env ⟨1, 1, (.abs (.inst 0))⟩ =
    laneStep 4 [laneOperand air_vAbs env 4 (.inst 0)] air_vAbs_k1 :=
  evalLanes_step (vs := [(.inst 0)]) (op' := (.abs (.inst 0))) (c := 5) rfl rfl
theorem air_vAbs_w1 (va : Zig.Vec (BitVec 32) 4) :
    laneStep 4 [pure (4, va.lanes.toList.map (Value.int true 32))] air_vAbs_k1 =
      Value.ofVec (Value.int false 32) <$> va.mapM (fun a => (Value.toBV 32) <$> air_vAbs_k1 (laneEnv [(4, [(Value.int true 32) a])] 0)) :=
  laneStep_map (Value.toBV 32) fun a => by simp only [air_vAbs_k1, air_sem]
attribute [local air_sem ↓] air_vAbs_ok0
attribute [local air_sem] air_vAbs_v1 air_vAbs_w1 air_vAbs_k1

theorem air_vAbs_slots : slotsOf air_vAbs = [] := slotsOf_flat 1 (by decide +kernel)
attribute [local air_sem ↓] air_vAbs_slots

theorem air_vBits_name : air_vBits.name = "vectors.vBits" := rfl
theorem air_vBits_dialect : air_vBits.dialect = { version := Air2Lean.ZigVersion.v0_16_0, arch := "x86_64", os := "linux", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["64bit", "cmov", "cx8", "fxsr", "idivq_to_divl", "macrofusion", "mmx", "nopl", "slow_3ops_lea", "slow_incdec", "sse", "sse2", "vzeroupper", "x87"], linkLibc := (some false), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_vBits_body : air_vBits.body =
  #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 0, (.arg 1)⟩,
    ⟨7, 1, (.line 2)⟩,
    ⟨2, 0, (.not (.inst 1))⟩,
    ⟨3, 0, (.bit .and (.inst 0) (.inst 2))⟩,
    ⟨4, 0, (.bit .or (.inst 0) (.inst 1))⟩,
    ⟨5, 0, (.bit .xor (.inst 3) (.inst 4))⟩,
    ⟨8, 1, (.line 2)⟩,
    ⟨6, 2, (.ret (.inst 5))⟩] := rfl
theorem air_vBits_types : air_vBits.types = #[(.vector 4 3), .void, .noreturn, (.int false 32)] := rfl
theorem air_vBits_layouts : air_vBits.layouts = #[{ size := (some 16), align := (some 16), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := true, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_vBits_params : air_vBits.params = #[0, 0] := rfl
theorem air_vBits_abiCalls : air_vBits.abiCalls = #[] := (rfl)
theorem air_vBits_ioModel : air_vBits.ioModel = .std := rfl
attribute [local air_sem] air_vBits_name air_vBits_dialect air_vBits_body air_vBits_types air_vBits_layouts air_vBits_params air_vBits_abiCalls air_vBits_ioModel


theorem air_vBits_typed0 (n : Nat) :
    Typed air_vBits (n + 2) 0 ((Value.ofVec (Value.int false 32)) : Zig.Vec (BitVec 32) 4 → Value) (Value.toVec 4 (Value.toBV 32)) :=
  (Typed.vec (f := air_vBits) (m := n + 1) (t := 0) rfl rfl (Typed.int (f := air_vBits) (n := n + 0) (t := 3) (s := false) (w := 32) rfl) : _)
theorem air_vBits_ok0 (w : Value) (h : Encodes (Value.ofVec (Value.int false 32)) (Value.toVec 4 (Value.toBV 32)) w) : valOkIn air_vBits (air_vBits.types.size + 1) 0 w = true :=
  (air_vBits_typed0 3).ok_of h
def air_vBits_k2 (env : Env) : Zig.Result Value := evalPure air_vBits env ⟨2, 3, (.not (.inst 0))⟩
theorem air_vBits_v2 (env : Env) : evalLanes air_vBits env ⟨2, 0, (.not (.inst 1))⟩ =
    laneStep 4 [laneOperand air_vBits env 4 (.inst 1)] air_vBits_k2 :=
  evalLanes_step (vs := [(.inst 1)]) (op' := (.not (.inst 0))) (c := 3) rfl rfl
theorem air_vBits_w2 (va : Zig.Vec (BitVec 32) 4) :
    laneStep 4 [pure (3, va.lanes.toList.map (Value.int false 32))] air_vBits_k2 =
      Value.ofVec (Value.int false 32) <$> va.mapM (fun a => (Value.toBV 32) <$> air_vBits_k2 (laneEnv [(3, [(Value.int false 32) a])] 0)) :=
  laneStep_map (Value.toBV 32) fun a => by simp only [air_vBits_k2, air_sem]
def air_vBits_k3 (env : Env) : Zig.Result Value := evalPure air_vBits env ⟨3, 3, (.bit .and (.inst 0) (.inst 1))⟩
theorem air_vBits_v3 (env : Env) : evalLanes air_vBits env ⟨3, 0, (.bit .and (.inst 0) (.inst 2))⟩ =
    laneStep 4 [laneOperand air_vBits env 4 (.inst 0), laneOperand air_vBits env 4 (.inst 2)] air_vBits_k3 :=
  evalLanes_step (vs := [(.inst 0), (.inst 2)]) (op' := (.bit .and (.inst 0) (.inst 1))) (c := 3) rfl rfl
theorem air_vBits_w3 (va : Zig.Vec (BitVec 32) 4) (vb : Zig.Vec (BitVec 32) 4) :
    laneStep 4 [pure (3, va.lanes.toList.map (Value.int false 32)), pure (3, vb.lanes.toList.map (Value.int false 32))] air_vBits_k3 =
      Value.ofVec (Value.int false 32) <$> Zig.Vec.map2M (fun a b => (Value.toBV 32) <$> air_vBits_k3 (laneEnv [(3, [(Value.int false 32) a]), (3, [(Value.int false 32) b])] 0)) va vb :=
  laneStep_map2 (Value.toBV 32) fun a b => by simp only [air_vBits_k3, air_sem]
def air_vBits_k4 (env : Env) : Zig.Result Value := evalPure air_vBits env ⟨4, 3, (.bit .or (.inst 0) (.inst 1))⟩
theorem air_vBits_v4 (env : Env) : evalLanes air_vBits env ⟨4, 0, (.bit .or (.inst 0) (.inst 1))⟩ =
    laneStep 4 [laneOperand air_vBits env 4 (.inst 0), laneOperand air_vBits env 4 (.inst 1)] air_vBits_k4 :=
  evalLanes_step (vs := [(.inst 0), (.inst 1)]) (op' := (.bit .or (.inst 0) (.inst 1))) (c := 3) rfl rfl
theorem air_vBits_w4 (va : Zig.Vec (BitVec 32) 4) (vb : Zig.Vec (BitVec 32) 4) :
    laneStep 4 [pure (3, va.lanes.toList.map (Value.int false 32)), pure (3, vb.lanes.toList.map (Value.int false 32))] air_vBits_k4 =
      Value.ofVec (Value.int false 32) <$> Zig.Vec.map2M (fun a b => (Value.toBV 32) <$> air_vBits_k4 (laneEnv [(3, [(Value.int false 32) a]), (3, [(Value.int false 32) b])] 0)) va vb :=
  laneStep_map2 (Value.toBV 32) fun a b => by simp only [air_vBits_k4, air_sem]
def air_vBits_k5 (env : Env) : Zig.Result Value := evalPure air_vBits env ⟨5, 3, (.bit .xor (.inst 0) (.inst 1))⟩
theorem air_vBits_v5 (env : Env) : evalLanes air_vBits env ⟨5, 0, (.bit .xor (.inst 3) (.inst 4))⟩ =
    laneStep 4 [laneOperand air_vBits env 4 (.inst 3), laneOperand air_vBits env 4 (.inst 4)] air_vBits_k5 :=
  evalLanes_step (vs := [(.inst 3), (.inst 4)]) (op' := (.bit .xor (.inst 0) (.inst 1))) (c := 3) rfl rfl
theorem air_vBits_w5 (va : Zig.Vec (BitVec 32) 4) (vb : Zig.Vec (BitVec 32) 4) :
    laneStep 4 [pure (3, va.lanes.toList.map (Value.int false 32)), pure (3, vb.lanes.toList.map (Value.int false 32))] air_vBits_k5 =
      Value.ofVec (Value.int false 32) <$> Zig.Vec.map2M (fun a b => (Value.toBV 32) <$> air_vBits_k5 (laneEnv [(3, [(Value.int false 32) a]), (3, [(Value.int false 32) b])] 0)) va vb :=
  laneStep_map2 (Value.toBV 32) fun a b => by simp only [air_vBits_k5, air_sem]
attribute [local air_sem ↓] air_vBits_ok0
attribute [local air_sem] air_vBits_v2 air_vBits_w2 air_vBits_k2 air_vBits_v3 air_vBits_w3 air_vBits_k3 air_vBits_v4 air_vBits_w4 air_vBits_k4 air_vBits_v5 air_vBits_w5 air_vBits_k5

theorem air_vBits_slots : slotsOf air_vBits = [] := slotsOf_flat 1 (by decide +kernel)
attribute [local air_sem ↓] air_vBits_slots

theorem air_vLess_name : air_vLess.name = "vectors.vLess" := rfl
theorem air_vLess_dialect : air_vLess.dialect = { version := Air2Lean.ZigVersion.v0_16_0, arch := "x86_64", os := "linux", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["64bit", "cmov", "cx8", "fxsr", "idivq_to_divl", "macrofusion", "mmx", "nopl", "slow_3ops_lea", "slow_incdec", "sse", "sse2", "vzeroupper", "x87"], linkLibc := (some false), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_vLess_body : air_vLess.body =
  #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 0, (.arg 1)⟩,
    ⟨5, 1, (.line 2)⟩,
    ⟨2, 2, (.cmp .lt (.inst 0) (.inst 1))⟩,
    ⟨3, 0, (.select (.inst 2) (.inst 0) (.inst 1))⟩,
    ⟨6, 1, (.line 2)⟩,
    ⟨4, 3, (.ret (.inst 3))⟩] := rfl
theorem air_vLess_types : air_vLess.types = #[(.vector 4 4), .void, (.vector 4 5), .noreturn, (.int true 32), .bool] := rfl
theorem air_vLess_layouts : air_vLess.layouts = #[{ size := (some 16), align := (some 16), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := true, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := true, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_vLess_params : air_vLess.params = #[0, 0] := rfl
theorem air_vLess_abiCalls : air_vLess.abiCalls = #[] := (rfl)
theorem air_vLess_ioModel : air_vLess.ioModel = .std := rfl
attribute [local air_sem] air_vLess_name air_vLess_dialect air_vLess_body air_vLess_types air_vLess_layouts air_vLess_params air_vLess_abiCalls air_vLess_ioModel


theorem air_vLess_typed0 (n : Nat) :
    Typed air_vLess (n + 2) 0 ((Value.ofVec (Value.int true 32)) : Zig.Vec (BitVec 32) 4 → Value) (Value.toVec 4 (Value.toBV 32)) :=
  (Typed.vec (f := air_vLess) (m := n + 1) (t := 0) rfl rfl (Typed.int (f := air_vLess) (n := n + 0) (t := 4) (s := true) (w := 32) rfl) : _)
theorem air_vLess_ok0 (w : Value) (h : Encodes (Value.ofVec (Value.int true 32)) (Value.toVec 4 (Value.toBV 32)) w) : valOkIn air_vLess (air_vLess.types.size + 1) 0 w = true :=
  (air_vLess_typed0 5).ok_of h
def air_vLess_k2 (env : Env) : Zig.Result Value := evalPure air_vLess env ⟨2, 5, (.cmp .lt (.inst 0) (.inst 1))⟩
theorem air_vLess_v2 (env : Env) : evalLanes air_vLess env ⟨2, 2, (.cmp .lt (.inst 0) (.inst 1))⟩ =
    laneStep 4 [laneOperand air_vLess env 4 (.inst 0), laneOperand air_vLess env 4 (.inst 1)] air_vLess_k2 :=
  evalLanes_step (vs := [(.inst 0), (.inst 1)]) (op' := (.cmp .lt (.inst 0) (.inst 1))) (c := 5) rfl rfl
theorem air_vLess_w2 (va : Zig.Vec (BitVec 32) 4) (vb : Zig.Vec (BitVec 32) 4) :
    laneStep 4 [pure (4, va.lanes.toList.map (Value.int true 32)), pure (4, vb.lanes.toList.map (Value.int true 32))] air_vLess_k2 =
      Value.ofVec Value.bool <$> Zig.Vec.map2M (fun a b => Value.toBool <$> air_vLess_k2 (laneEnv [(4, [(Value.int true 32) a]), (4, [(Value.int true 32) b])] 0)) va vb :=
  laneStep_map2 Value.toBool fun a b => by simp only [air_vLess_k2, air_sem]
attribute [local air_sem ↓] air_vLess_ok0
attribute [local air_sem] air_vLess_v2 air_vLess_w2 air_vLess_k2

theorem air_vLess_slots : slotsOf air_vLess = [] := slotsOf_flat 1 (by decide +kernel)
attribute [local air_sem ↓] air_vLess_slots

theorem air_vMinMax_name : air_vMinMax.name = "vectors.vMinMax" := rfl
theorem air_vMinMax_dialect : air_vMinMax.dialect = { version := Air2Lean.ZigVersion.v0_16_0, arch := "x86_64", os := "linux", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["64bit", "cmov", "cx8", "fxsr", "idivq_to_divl", "macrofusion", "mmx", "nopl", "slow_3ops_lea", "slow_incdec", "sse", "sse2", "vzeroupper", "x87"], linkLibc := (some false), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_vMinMax_body : air_vMinMax.body =
  #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 0, (.arg 1)⟩,
    ⟨6, 1, (.line 2)⟩,
    ⟨2, 0, (.minMax false (.inst 0) (.inst 1))⟩,
    ⟨3, 0, (.minMax true (.inst 0) (.inst 1))⟩,
    ⟨4, 0, (.arith .add .wrap (.inst 2) (.inst 3))⟩,
    ⟨7, 1, (.line 2)⟩,
    ⟨5, 2, (.ret (.inst 4))⟩] := rfl
theorem air_vMinMax_types : air_vMinMax.types = #[(.vector 4 3), .void, .noreturn, (.int true 32)] := rfl
theorem air_vMinMax_layouts : air_vMinMax.layouts = #[{ size := (some 16), align := (some 16), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := true, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_vMinMax_params : air_vMinMax.params = #[0, 0] := rfl
theorem air_vMinMax_abiCalls : air_vMinMax.abiCalls = #[] := (rfl)
theorem air_vMinMax_ioModel : air_vMinMax.ioModel = .std := rfl
attribute [local air_sem] air_vMinMax_name air_vMinMax_dialect air_vMinMax_body air_vMinMax_types air_vMinMax_layouts air_vMinMax_params air_vMinMax_abiCalls air_vMinMax_ioModel


theorem air_vMinMax_typed0 (n : Nat) :
    Typed air_vMinMax (n + 2) 0 ((Value.ofVec (Value.int true 32)) : Zig.Vec (BitVec 32) 4 → Value) (Value.toVec 4 (Value.toBV 32)) :=
  (Typed.vec (f := air_vMinMax) (m := n + 1) (t := 0) rfl rfl (Typed.int (f := air_vMinMax) (n := n + 0) (t := 3) (s := true) (w := 32) rfl) : _)
theorem air_vMinMax_ok0 (w : Value) (h : Encodes (Value.ofVec (Value.int true 32)) (Value.toVec 4 (Value.toBV 32)) w) : valOkIn air_vMinMax (air_vMinMax.types.size + 1) 0 w = true :=
  (air_vMinMax_typed0 3).ok_of h
def air_vMinMax_k2 (env : Env) : Zig.Result Value := evalPure air_vMinMax env ⟨2, 3, (.minMax false (.inst 0) (.inst 1))⟩
theorem air_vMinMax_v2 (env : Env) : evalLanes air_vMinMax env ⟨2, 0, (.minMax false (.inst 0) (.inst 1))⟩ =
    laneStep 4 [laneOperand air_vMinMax env 4 (.inst 0), laneOperand air_vMinMax env 4 (.inst 1)] air_vMinMax_k2 :=
  evalLanes_step (vs := [(.inst 0), (.inst 1)]) (op' := (.minMax false (.inst 0) (.inst 1))) (c := 3) rfl rfl
theorem air_vMinMax_w2 (va : Zig.Vec (BitVec 32) 4) (vb : Zig.Vec (BitVec 32) 4) :
    laneStep 4 [pure (3, va.lanes.toList.map (Value.int true 32)), pure (3, vb.lanes.toList.map (Value.int true 32))] air_vMinMax_k2 =
      Value.ofVec (Value.int true 32) <$> Zig.Vec.map2M (fun a b => (Value.toBV 32) <$> air_vMinMax_k2 (laneEnv [(3, [(Value.int true 32) a]), (3, [(Value.int true 32) b])] 0)) va vb :=
  laneStep_map2 (Value.toBV 32) fun a b => by simp only [air_vMinMax_k2, air_sem]
def air_vMinMax_k3 (env : Env) : Zig.Result Value := evalPure air_vMinMax env ⟨3, 3, (.minMax true (.inst 0) (.inst 1))⟩
theorem air_vMinMax_v3 (env : Env) : evalLanes air_vMinMax env ⟨3, 0, (.minMax true (.inst 0) (.inst 1))⟩ =
    laneStep 4 [laneOperand air_vMinMax env 4 (.inst 0), laneOperand air_vMinMax env 4 (.inst 1)] air_vMinMax_k3 :=
  evalLanes_step (vs := [(.inst 0), (.inst 1)]) (op' := (.minMax true (.inst 0) (.inst 1))) (c := 3) rfl rfl
theorem air_vMinMax_w3 (va : Zig.Vec (BitVec 32) 4) (vb : Zig.Vec (BitVec 32) 4) :
    laneStep 4 [pure (3, va.lanes.toList.map (Value.int true 32)), pure (3, vb.lanes.toList.map (Value.int true 32))] air_vMinMax_k3 =
      Value.ofVec (Value.int true 32) <$> Zig.Vec.map2M (fun a b => (Value.toBV 32) <$> air_vMinMax_k3 (laneEnv [(3, [(Value.int true 32) a]), (3, [(Value.int true 32) b])] 0)) va vb :=
  laneStep_map2 (Value.toBV 32) fun a b => by simp only [air_vMinMax_k3, air_sem]
def air_vMinMax_k4 (env : Env) : Zig.Result Value := evalPure air_vMinMax env ⟨4, 3, (.arith .add .wrap (.inst 0) (.inst 1))⟩
theorem air_vMinMax_v4 (env : Env) : evalLanes air_vMinMax env ⟨4, 0, (.arith .add .wrap (.inst 2) (.inst 3))⟩ =
    laneStep 4 [laneOperand air_vMinMax env 4 (.inst 2), laneOperand air_vMinMax env 4 (.inst 3)] air_vMinMax_k4 :=
  evalLanes_step (vs := [(.inst 2), (.inst 3)]) (op' := (.arith .add .wrap (.inst 0) (.inst 1))) (c := 3) rfl rfl
theorem air_vMinMax_w4 (va : Zig.Vec (BitVec 32) 4) (vb : Zig.Vec (BitVec 32) 4) :
    laneStep 4 [pure (3, va.lanes.toList.map (Value.int true 32)), pure (3, vb.lanes.toList.map (Value.int true 32))] air_vMinMax_k4 =
      Value.ofVec (Value.int true 32) <$> Zig.Vec.map2M (fun a b => (Value.toBV 32) <$> air_vMinMax_k4 (laneEnv [(3, [(Value.int true 32) a]), (3, [(Value.int true 32) b])] 0)) va vb :=
  laneStep_map2 (Value.toBV 32) fun a b => by simp only [air_vMinMax_k4, air_sem]
attribute [local air_sem ↓] air_vMinMax_ok0
attribute [local air_sem] air_vMinMax_v2 air_vMinMax_w2 air_vMinMax_k2 air_vMinMax_v3 air_vMinMax_w3 air_vMinMax_k3 air_vMinMax_v4 air_vMinMax_w4 air_vMinMax_k4

theorem air_vMinMax_slots : slotsOf air_vMinMax = [] := slotsOf_flat 1 (by decide +kernel)
attribute [local air_sem ↓] air_vMinMax_slots

theorem air_vNarrow_name : air_vNarrow.name = "vectors.vNarrow" := rfl
theorem air_vNarrow_dialect : air_vNarrow.dialect = { version := Air2Lean.ZigVersion.v0_16_0, arch := "x86_64", os := "linux", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["64bit", "cmov", "cx8", "fxsr", "idivq_to_divl", "macrofusion", "mmx", "nopl", "slow_3ops_lea", "slow_incdec", "sse", "sse2", "vzeroupper", "x87"], linkLibc := (some false), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_vNarrow_body : air_vNarrow.body =
  #[⟨0, 0, (.arg 0)⟩,
    ⟨3, 2, (.line 2)⟩,
    ⟨1, 1, (.intCast true (.inst 0))⟩,
    ⟨4, 2, (.line 2)⟩,
    ⟨2, 3, (.ret (.inst 1))⟩] := rfl
theorem air_vNarrow_types : air_vNarrow.types = #[(.vector 4 4), (.vector 4 5), .void, .noreturn, (.int true 32), (.int true 16)] := rfl
theorem air_vNarrow_layouts : air_vNarrow.layouts = #[{ size := (some 16), align := (some 16), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := true, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := true, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 2), align := (some 2), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_vNarrow_params : air_vNarrow.params = #[0] := rfl
theorem air_vNarrow_abiCalls : air_vNarrow.abiCalls = #[] := (rfl)
theorem air_vNarrow_ioModel : air_vNarrow.ioModel = .std := rfl
attribute [local air_sem] air_vNarrow_name air_vNarrow_dialect air_vNarrow_body air_vNarrow_types air_vNarrow_layouts air_vNarrow_params air_vNarrow_abiCalls air_vNarrow_ioModel


theorem air_vNarrow_typed0 (n : Nat) :
    Typed air_vNarrow (n + 2) 0 ((Value.ofVec (Value.int true 32)) : Zig.Vec (BitVec 32) 4 → Value) (Value.toVec 4 (Value.toBV 32)) :=
  (Typed.vec (f := air_vNarrow) (m := n + 1) (t := 0) rfl rfl (Typed.int (f := air_vNarrow) (n := n + 0) (t := 4) (s := true) (w := 32) rfl) : _)
theorem air_vNarrow_ok0 (w : Value) (h : Encodes (Value.ofVec (Value.int true 32)) (Value.toVec 4 (Value.toBV 32)) w) : valOkIn air_vNarrow (air_vNarrow.types.size + 1) 0 w = true :=
  (air_vNarrow_typed0 5).ok_of h
def air_vNarrow_k1 (env : Env) : Zig.Result Value := evalPure air_vNarrow env ⟨1, 5, (.intCast true (.inst 0))⟩
theorem air_vNarrow_v1 (env : Env) : evalLanes air_vNarrow env ⟨1, 1, (.intCast true (.inst 0))⟩ =
    laneStep 4 [laneOperand air_vNarrow env 4 (.inst 0)] air_vNarrow_k1 :=
  evalLanes_step (vs := [(.inst 0)]) (op' := (.intCast true (.inst 0))) (c := 5) rfl rfl
theorem air_vNarrow_w1 (va : Zig.Vec (BitVec 32) 4) :
    laneStep 4 [pure (4, va.lanes.toList.map (Value.int true 32))] air_vNarrow_k1 =
      Value.ofVec (Value.int true 16) <$> va.mapM (fun a => (Value.toBV 16) <$> air_vNarrow_k1 (laneEnv [(4, [(Value.int true 32) a])] 0)) :=
  laneStep_map (Value.toBV 16) fun a => by simp only [air_vNarrow_k1, air_sem]
attribute [local air_sem ↓] air_vNarrow_ok0
attribute [local air_sem] air_vNarrow_v1 air_vNarrow_w1 air_vNarrow_k1

theorem air_vNarrow_slots : slotsOf air_vNarrow = [] := slotsOf_flat 1 (by decide +kernel)
attribute [local air_sem ↓] air_vNarrow_slots

theorem air_vShift_name : air_vShift.name = "vectors.vShift" := rfl
theorem air_vShift_dialect : air_vShift.dialect = { version := Air2Lean.ZigVersion.v0_16_0, arch := "x86_64", os := "linux", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["64bit", "cmov", "cx8", "fxsr", "idivq_to_divl", "macrofusion", "mmx", "nopl", "slow_3ops_lea", "slow_incdec", "sse", "sse2", "vzeroupper", "x87"], linkLibc := (some false), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_vShift_body : air_vShift.body =
  #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 0, (.arg 1)⟩,
    ⟨7, 1, (.line 2)⟩,
    ⟨2, 2, (.trunc (.inst 1))⟩,
    ⟨8, 1, (.dbg (some "k") (some (.inst 2)))⟩,
    ⟨9, 1, (.line 3)⟩,
    ⟨3, 0, (.shift .shl (.inst 0) (.inst 2))⟩,
    ⟨10, 1, (.line 3)⟩,
    ⟨4, 0, (.shift .shr (.inst 0) (.inst 2))⟩,
    ⟨5, 0, (.bit .or (.inst 3) (.inst 4))⟩,
    ⟨11, 1, (.line 3)⟩,
    ⟨6, 3, (.ret (.inst 5))⟩] := rfl
theorem air_vShift_types : air_vShift.types = #[(.vector 4 4), .void, (.vector 4 5), .noreturn, (.int false 32), (.int false 5)] := rfl
theorem air_vShift_layouts : air_vShift.layouts = #[{ size := (some 16), align := (some 16), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := true, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := true, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_vShift_params : air_vShift.params = #[0, 0] := rfl
theorem air_vShift_abiCalls : air_vShift.abiCalls = #[] := (rfl)
theorem air_vShift_ioModel : air_vShift.ioModel = .std := rfl
attribute [local air_sem] air_vShift_name air_vShift_dialect air_vShift_body air_vShift_types air_vShift_layouts air_vShift_params air_vShift_abiCalls air_vShift_ioModel


theorem air_vShift_typed0 (n : Nat) :
    Typed air_vShift (n + 2) 0 ((Value.ofVec (Value.int false 32)) : Zig.Vec (BitVec 32) 4 → Value) (Value.toVec 4 (Value.toBV 32)) :=
  (Typed.vec (f := air_vShift) (m := n + 1) (t := 0) rfl rfl (Typed.int (f := air_vShift) (n := n + 0) (t := 4) (s := false) (w := 32) rfl) : _)
theorem air_vShift_ok0 (w : Value) (h : Encodes (Value.ofVec (Value.int false 32)) (Value.toVec 4 (Value.toBV 32)) w) : valOkIn air_vShift (air_vShift.types.size + 1) 0 w = true :=
  (air_vShift_typed0 5).ok_of h
def air_vShift_k2 (env : Env) : Zig.Result Value := evalPure air_vShift env ⟨2, 5, (.trunc (.inst 0))⟩
theorem air_vShift_v2 (env : Env) : evalLanes air_vShift env ⟨2, 2, (.trunc (.inst 1))⟩ =
    laneStep 4 [laneOperand air_vShift env 4 (.inst 1)] air_vShift_k2 :=
  evalLanes_step (vs := [(.inst 1)]) (op' := (.trunc (.inst 0))) (c := 5) rfl rfl
theorem air_vShift_w2 (va : Zig.Vec (BitVec 32) 4) :
    laneStep 4 [pure (4, va.lanes.toList.map (Value.int false 32))] air_vShift_k2 =
      Value.ofVec (Value.int false 5) <$> va.mapM (fun a => (Value.toBV 5) <$> air_vShift_k2 (laneEnv [(4, [(Value.int false 32) a])] 0)) :=
  laneStep_map (Value.toBV 5) fun a => by simp only [air_vShift_k2, air_sem]
def air_vShift_k3 (env : Env) : Zig.Result Value := evalPure air_vShift env ⟨3, 4, (.shift .shl (.inst 0) (.inst 1))⟩
theorem air_vShift_v3 (env : Env) : evalLanes air_vShift env ⟨3, 0, (.shift .shl (.inst 0) (.inst 2))⟩ =
    laneStep 4 [laneOperand air_vShift env 4 (.inst 0), laneOperand air_vShift env 4 (.inst 2)] air_vShift_k3 :=
  evalLanes_step (vs := [(.inst 0), (.inst 2)]) (op' := (.shift .shl (.inst 0) (.inst 1))) (c := 4) rfl rfl
theorem air_vShift_w3 (va : Zig.Vec (BitVec 32) 4) (vb : Zig.Vec (BitVec 5) 4) :
    laneStep 4 [pure (4, va.lanes.toList.map (Value.int false 32)), pure (5, vb.lanes.toList.map (Value.int false 5))] air_vShift_k3 =
      Value.ofVec (Value.int false 32) <$> Zig.Vec.map2M (fun a b => (Value.toBV 32) <$> air_vShift_k3 (laneEnv [(4, [(Value.int false 32) a]), (5, [(Value.int false 5) b])] 0)) va vb :=
  laneStep_map2 (Value.toBV 32) fun a b => by simp only [air_vShift_k3, air_sem]
def air_vShift_k4 (env : Env) : Zig.Result Value := evalPure air_vShift env ⟨4, 4, (.shift .shr (.inst 0) (.inst 1))⟩
theorem air_vShift_v4 (env : Env) : evalLanes air_vShift env ⟨4, 0, (.shift .shr (.inst 0) (.inst 2))⟩ =
    laneStep 4 [laneOperand air_vShift env 4 (.inst 0), laneOperand air_vShift env 4 (.inst 2)] air_vShift_k4 :=
  evalLanes_step (vs := [(.inst 0), (.inst 2)]) (op' := (.shift .shr (.inst 0) (.inst 1))) (c := 4) rfl rfl
theorem air_vShift_w4 (va : Zig.Vec (BitVec 32) 4) (vb : Zig.Vec (BitVec 5) 4) :
    laneStep 4 [pure (4, va.lanes.toList.map (Value.int false 32)), pure (5, vb.lanes.toList.map (Value.int false 5))] air_vShift_k4 =
      Value.ofVec (Value.int false 32) <$> Zig.Vec.map2M (fun a b => (Value.toBV 32) <$> air_vShift_k4 (laneEnv [(4, [(Value.int false 32) a]), (5, [(Value.int false 5) b])] 0)) va vb :=
  laneStep_map2 (Value.toBV 32) fun a b => by simp only [air_vShift_k4, air_sem]
def air_vShift_k5 (env : Env) : Zig.Result Value := evalPure air_vShift env ⟨5, 4, (.bit .or (.inst 0) (.inst 1))⟩
theorem air_vShift_v5 (env : Env) : evalLanes air_vShift env ⟨5, 0, (.bit .or (.inst 3) (.inst 4))⟩ =
    laneStep 4 [laneOperand air_vShift env 4 (.inst 3), laneOperand air_vShift env 4 (.inst 4)] air_vShift_k5 :=
  evalLanes_step (vs := [(.inst 3), (.inst 4)]) (op' := (.bit .or (.inst 0) (.inst 1))) (c := 4) rfl rfl
theorem air_vShift_w5 (va : Zig.Vec (BitVec 32) 4) (vb : Zig.Vec (BitVec 32) 4) :
    laneStep 4 [pure (4, va.lanes.toList.map (Value.int false 32)), pure (4, vb.lanes.toList.map (Value.int false 32))] air_vShift_k5 =
      Value.ofVec (Value.int false 32) <$> Zig.Vec.map2M (fun a b => (Value.toBV 32) <$> air_vShift_k5 (laneEnv [(4, [(Value.int false 32) a]), (4, [(Value.int false 32) b])] 0)) va vb :=
  laneStep_map2 (Value.toBV 32) fun a b => by simp only [air_vShift_k5, air_sem]
attribute [local air_sem ↓] air_vShift_ok0
attribute [local air_sem] air_vShift_v2 air_vShift_w2 air_vShift_k2 air_vShift_v3 air_vShift_w3 air_vShift_k3 air_vShift_v4 air_vShift_w4 air_vShift_k4 air_vShift_v5 air_vShift_w5 air_vShift_k5

theorem air_vShift_slots : slotsOf air_vShift = [] := slotsOf_flat 1 (by decide +kernel)
attribute [local air_sem ↓] air_vShift_slots

theorem air_xorLanes_name : air_xorLanes.name = "vectors.xorLanes" := rfl
theorem air_xorLanes_dialect : air_xorLanes.dialect = { version := Air2Lean.ZigVersion.v0_16_0, arch := "x86_64", os := "linux", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["64bit", "cmov", "cx8", "fxsr", "idivq_to_divl", "macrofusion", "mmx", "nopl", "slow_3ops_lea", "slow_incdec", "sse", "sse2", "vzeroupper", "x87"], linkLibc := (some false), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_xorLanes_body : air_xorLanes.body =
  #[⟨0, 0, (.arg 0)⟩,
    ⟨3, 2, (.line 2)⟩,
    ⟨1, 1, (.reduce .xor (.inst 0))⟩,
    ⟨4, 2, (.line 2)⟩,
    ⟨2, 3, (.ret (.inst 1))⟩] := rfl
theorem air_xorLanes_types : air_xorLanes.types = #[(.vector 4 1), (.int false 32), .void, .noreturn] := rfl
theorem air_xorLanes_layouts : air_xorLanes.layouts = #[{ size := (some 16), align := (some 16), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := true, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_xorLanes_params : air_xorLanes.params = #[0] := rfl
theorem air_xorLanes_abiCalls : air_xorLanes.abiCalls = #[] := (rfl)
theorem air_xorLanes_ioModel : air_xorLanes.ioModel = .std := rfl
attribute [local air_sem] air_xorLanes_name air_xorLanes_dialect air_xorLanes_body air_xorLanes_types air_xorLanes_layouts air_xorLanes_params air_xorLanes_abiCalls air_xorLanes_ioModel


theorem air_xorLanes_typed0 (n : Nat) :
    Typed air_xorLanes (n + 2) 0 ((Value.ofVec (Value.int false 32)) : Zig.Vec (BitVec 32) 4 → Value) (Value.toVec 4 (Value.toBV 32)) :=
  (Typed.vec (f := air_xorLanes) (m := n + 1) (t := 0) rfl rfl (Typed.int (f := air_xorLanes) (n := n + 0) (t := 1) (s := false) (w := 32) rfl) : _)
theorem air_xorLanes_ok0 (w : Value) (h : Encodes (Value.ofVec (Value.int false 32)) (Value.toVec 4 (Value.toBV 32)) w) : valOkIn air_xorLanes (air_xorLanes.types.size + 1) 0 w = true :=
  (air_xorLanes_typed0 3).ok_of h
attribute [local air_sem ↓] air_xorLanes_ok0

theorem air_xorLanes_slots : slotsOf air_xorLanes = [] := slotsOf_flat 1 (by decide +kernel)
attribute [local air_sem ↓] air_xorLanes_slots

theorem plain_0 : plain .std ["vectors.addTo"] = true := by decide +kernel
theorem callee_0 : panicOf? "debug.FullPanic((function 'defaultPanic')).divideByZero" = some .divByZero := rfl
theorem callee_1 : panicOf? "vectors.addTo" = none := (plain_at plain_0 0 rfl).1
theorem bound_1 : boundStdFn? "vectors.addTo" .std = none := (plain_at plain_0 0 rfl).2

/-- The certified functions, by fully qualified name. -/
def table : Table := [
  "vectors.addTo",
  "vectors.andLanes",
  "vectors.checkedAdd",
  "vectors.interleave",
  "vectors.maxLane",
  "vectors.minLane",
  "vectors.orLanes",
  "vectors.pick",
  "vectors.reverse",
  "vectors.sMod",
  "vectors.sRem",
  "vectors.satAdd",
  "vectors.splatAdd",
  "vectors.uDotWrap",
  "vectors.uMinLane",
  "vectors.vAbs",
  "vectors.vBits",
  "vectors.vLess",
  "vectors.vMinMax",
  "vectors.vNarrow",
  "vectors.vShift",
  "vectors.xorLanes"]

def genArms : List (String × (List Value → Zig.MemM Value)) := [
  ("vectors.addTo", fun args =>
    (fun _ => Value.void) <$> Vectors.addTo ((args.getD 0 .void).toPtr) (Value.toVec 4 (Value.toBV 32) (args.getD 1 .void))),
  ("vectors.andLanes", fun args =>
    StateT.lift ((fun v => (Value.int false 32 v)) <$> Vectors.andLanes (Value.toVec 4 (Value.toBV 32) (args.getD 0 .void)))),
  ("vectors.checkedAdd", fun args =>
    StateT.lift ((fun v => (Value.ofVec (Value.int false 32) v)) <$> Vectors.checkedAdd (Value.toVec 4 (Value.toBV 32) (args.getD 0 .void)) (Value.toVec 4 (Value.toBV 32) (args.getD 1 .void)))),
  ("vectors.interleave", fun args =>
    StateT.lift ((fun v => (Value.ofVec (Value.int false 32) v)) <$> Vectors.interleave (Value.toVec 4 (Value.toBV 32) (args.getD 0 .void)) (Value.toVec 4 (Value.toBV 32) (args.getD 1 .void)))),
  ("vectors.maxLane", fun args =>
    StateT.lift ((fun v => (Value.int true 32 v)) <$> Vectors.maxLane (Value.toVec 4 (Value.toBV 32) (args.getD 0 .void)))),
  ("vectors.minLane", fun args =>
    StateT.lift ((fun v => (Value.int true 32 v)) <$> Vectors.minLane (Value.toVec 4 (Value.toBV 32) (args.getD 0 .void)))),
  ("vectors.orLanes", fun args =>
    StateT.lift ((fun v => (Value.int false 32 v)) <$> Vectors.orLanes (Value.toVec 4 (Value.toBV 32) (args.getD 0 .void)))),
  ("vectors.pick", fun args =>
    StateT.lift ((fun v => (Value.ofVec (Value.int false 32) v)) <$> Vectors.pick (Value.toVec 4 Value.toBool (args.getD 0 .void)) (Value.toVec 4 (Value.toBV 32) (args.getD 1 .void)) (Value.toVec 4 (Value.toBV 32) (args.getD 2 .void)))),
  ("vectors.reverse", fun args =>
    StateT.lift ((fun v => (Value.ofVec (Value.int false 32) v)) <$> Vectors.reverse (Value.toVec 4 (Value.toBV 32) (args.getD 0 .void)))),
  ("vectors.sMod", fun args =>
    StateT.lift ((fun v => (Value.int true 32 v)) <$> Vectors.sMod ((args.getD 0 .void).toBV 32) ((args.getD 1 .void).toBV 32))),
  ("vectors.sRem", fun args =>
    StateT.lift ((fun v => (Value.int true 32 v)) <$> Vectors.sRem ((args.getD 0 .void).toBV 32) ((args.getD 1 .void).toBV 32))),
  ("vectors.satAdd", fun args =>
    StateT.lift ((fun v => (Value.ofVec (Value.int false 32) v)) <$> Vectors.satAdd (Value.toVec 4 (Value.toBV 32) (args.getD 0 .void)) (Value.toVec 4 (Value.toBV 32) (args.getD 1 .void)))),
  ("vectors.splatAdd", fun args =>
    StateT.lift ((fun v => (Value.ofVec (Value.int false 32) v)) <$> Vectors.splatAdd (Value.toVec 4 (Value.toBV 32) (args.getD 0 .void)) ((args.getD 1 .void).toBV 32))),
  ("vectors.uDotWrap", fun args =>
    StateT.lift ((fun v => (Value.int false 32 v)) <$> Vectors.uDotWrap (Value.toVec 4 (Value.toBV 32) (args.getD 0 .void)) (Value.toVec 4 (Value.toBV 32) (args.getD 1 .void)))),
  ("vectors.uMinLane", fun args =>
    StateT.lift ((fun v => (Value.int false 32 v)) <$> Vectors.uMinLane (Value.toVec 4 (Value.toBV 32) (args.getD 0 .void)))),
  ("vectors.vAbs", fun args =>
    StateT.lift ((fun v => (Value.ofVec (Value.int false 32) v)) <$> Vectors.vAbs (Value.toVec 4 (Value.toBV 32) (args.getD 0 .void)))),
  ("vectors.vBits", fun args =>
    StateT.lift ((fun v => (Value.ofVec (Value.int false 32) v)) <$> Vectors.vBits (Value.toVec 4 (Value.toBV 32) (args.getD 0 .void)) (Value.toVec 4 (Value.toBV 32) (args.getD 1 .void)))),
  ("vectors.vLess", fun args =>
    StateT.lift ((fun v => (Value.ofVec (Value.int true 32) v)) <$> Vectors.vLess (Value.toVec 4 (Value.toBV 32) (args.getD 0 .void)) (Value.toVec 4 (Value.toBV 32) (args.getD 1 .void)))),
  ("vectors.vMinMax", fun args =>
    StateT.lift ((fun v => (Value.ofVec (Value.int true 32) v)) <$> Vectors.vMinMax (Value.toVec 4 (Value.toBV 32) (args.getD 0 .void)) (Value.toVec 4 (Value.toBV 32) (args.getD 1 .void)))),
  ("vectors.vNarrow", fun args =>
    StateT.lift ((fun v => (Value.ofVec (Value.int true 16) v)) <$> Vectors.vNarrow (Value.toVec 4 (Value.toBV 32) (args.getD 0 .void)))),
  ("vectors.vShift", fun args =>
    StateT.lift ((fun v => (Value.ofVec (Value.int false 32) v)) <$> Vectors.vShift (Value.toVec 4 (Value.toBV 32) (args.getD 0 .void)) (Value.toVec 4 (Value.toBV 32) (args.getD 1 .void)))),
  ("vectors.xorLanes", fun args =>
    StateT.lift ((fun v => (Value.int false 32 v)) <$> Vectors.xorLanes (Value.toVec 4 (Value.toBV 32) (args.getD 0 .void))))]

theorem gen_names : (genArms.map (·.1)).Nodup :=
  names_of (names := ["vectors.addTo", "vectors.andLanes", "vectors.checkedAdd", "vectors.interleave", "vectors.maxLane", "vectors.minLane", "vectors.orLanes", "vectors.pick", "vectors.reverse", "vectors.sMod", "vectors.sRem", "vectors.satAdd", "vectors.splatAdd", "vectors.uDotWrap", "vectors.uMinLane", "vectors.vAbs", "vectors.vBits", "vectors.vLess", "vectors.vMinMax", "vectors.vNarrow", "vectors.vShift", "vectors.xorLanes"]) rfl (by decide +kernel)

/-- The generated definitions as a call oracle (arguments decoded by type). -/
def gen : Oracle := answer (fun _ _ => StateT.lift stuck) genArms

@[local air_sem] theorem gen_at_0 (args : List Value) : gen "vectors.addTo" args =
    (fun _ => Value.void) <$> Vectors.addTo ((args.getD 0 .void).toPtr) (Value.toVec 4 (Value.toBV 32) (args.getD 1 .void)) :=
  answer_at gen_names 0 rfl args
@[local air_sem] theorem gen_at_1 (args : List Value) : gen "vectors.andLanes" args =
    StateT.lift ((fun v => (Value.int false 32 v)) <$> Vectors.andLanes (Value.toVec 4 (Value.toBV 32) (args.getD 0 .void))) :=
  answer_at gen_names 1 rfl args
@[local air_sem] theorem gen_at_2 (args : List Value) : gen "vectors.checkedAdd" args =
    StateT.lift ((fun v => (Value.ofVec (Value.int false 32) v)) <$> Vectors.checkedAdd (Value.toVec 4 (Value.toBV 32) (args.getD 0 .void)) (Value.toVec 4 (Value.toBV 32) (args.getD 1 .void))) :=
  answer_at gen_names 2 rfl args
@[local air_sem] theorem gen_at_3 (args : List Value) : gen "vectors.interleave" args =
    StateT.lift ((fun v => (Value.ofVec (Value.int false 32) v)) <$> Vectors.interleave (Value.toVec 4 (Value.toBV 32) (args.getD 0 .void)) (Value.toVec 4 (Value.toBV 32) (args.getD 1 .void))) :=
  answer_at gen_names 3 rfl args
@[local air_sem] theorem gen_at_4 (args : List Value) : gen "vectors.maxLane" args =
    StateT.lift ((fun v => (Value.int true 32 v)) <$> Vectors.maxLane (Value.toVec 4 (Value.toBV 32) (args.getD 0 .void))) :=
  answer_at gen_names 4 rfl args
@[local air_sem] theorem gen_at_5 (args : List Value) : gen "vectors.minLane" args =
    StateT.lift ((fun v => (Value.int true 32 v)) <$> Vectors.minLane (Value.toVec 4 (Value.toBV 32) (args.getD 0 .void))) :=
  answer_at gen_names 5 rfl args
@[local air_sem] theorem gen_at_6 (args : List Value) : gen "vectors.orLanes" args =
    StateT.lift ((fun v => (Value.int false 32 v)) <$> Vectors.orLanes (Value.toVec 4 (Value.toBV 32) (args.getD 0 .void))) :=
  answer_at gen_names 6 rfl args
@[local air_sem] theorem gen_at_7 (args : List Value) : gen "vectors.pick" args =
    StateT.lift ((fun v => (Value.ofVec (Value.int false 32) v)) <$> Vectors.pick (Value.toVec 4 Value.toBool (args.getD 0 .void)) (Value.toVec 4 (Value.toBV 32) (args.getD 1 .void)) (Value.toVec 4 (Value.toBV 32) (args.getD 2 .void))) :=
  answer_at gen_names 7 rfl args
@[local air_sem] theorem gen_at_8 (args : List Value) : gen "vectors.reverse" args =
    StateT.lift ((fun v => (Value.ofVec (Value.int false 32) v)) <$> Vectors.reverse (Value.toVec 4 (Value.toBV 32) (args.getD 0 .void))) :=
  answer_at gen_names 8 rfl args
@[local air_sem] theorem gen_at_9 (args : List Value) : gen "vectors.sMod" args =
    StateT.lift ((fun v => (Value.int true 32 v)) <$> Vectors.sMod ((args.getD 0 .void).toBV 32) ((args.getD 1 .void).toBV 32)) :=
  answer_at gen_names 9 rfl args
@[local air_sem] theorem gen_at_10 (args : List Value) : gen "vectors.sRem" args =
    StateT.lift ((fun v => (Value.int true 32 v)) <$> Vectors.sRem ((args.getD 0 .void).toBV 32) ((args.getD 1 .void).toBV 32)) :=
  answer_at gen_names 10 rfl args
@[local air_sem] theorem gen_at_11 (args : List Value) : gen "vectors.satAdd" args =
    StateT.lift ((fun v => (Value.ofVec (Value.int false 32) v)) <$> Vectors.satAdd (Value.toVec 4 (Value.toBV 32) (args.getD 0 .void)) (Value.toVec 4 (Value.toBV 32) (args.getD 1 .void))) :=
  answer_at gen_names 11 rfl args
@[local air_sem] theorem gen_at_12 (args : List Value) : gen "vectors.splatAdd" args =
    StateT.lift ((fun v => (Value.ofVec (Value.int false 32) v)) <$> Vectors.splatAdd (Value.toVec 4 (Value.toBV 32) (args.getD 0 .void)) ((args.getD 1 .void).toBV 32)) :=
  answer_at gen_names 12 rfl args
@[local air_sem] theorem gen_at_13 (args : List Value) : gen "vectors.uDotWrap" args =
    StateT.lift ((fun v => (Value.int false 32 v)) <$> Vectors.uDotWrap (Value.toVec 4 (Value.toBV 32) (args.getD 0 .void)) (Value.toVec 4 (Value.toBV 32) (args.getD 1 .void))) :=
  answer_at gen_names 13 rfl args
@[local air_sem] theorem gen_at_14 (args : List Value) : gen "vectors.uMinLane" args =
    StateT.lift ((fun v => (Value.int false 32 v)) <$> Vectors.uMinLane (Value.toVec 4 (Value.toBV 32) (args.getD 0 .void))) :=
  answer_at gen_names 14 rfl args
@[local air_sem] theorem gen_at_15 (args : List Value) : gen "vectors.vAbs" args =
    StateT.lift ((fun v => (Value.ofVec (Value.int false 32) v)) <$> Vectors.vAbs (Value.toVec 4 (Value.toBV 32) (args.getD 0 .void))) :=
  answer_at gen_names 15 rfl args
@[local air_sem] theorem gen_at_16 (args : List Value) : gen "vectors.vBits" args =
    StateT.lift ((fun v => (Value.ofVec (Value.int false 32) v)) <$> Vectors.vBits (Value.toVec 4 (Value.toBV 32) (args.getD 0 .void)) (Value.toVec 4 (Value.toBV 32) (args.getD 1 .void))) :=
  answer_at gen_names 16 rfl args
@[local air_sem] theorem gen_at_17 (args : List Value) : gen "vectors.vLess" args =
    StateT.lift ((fun v => (Value.ofVec (Value.int true 32) v)) <$> Vectors.vLess (Value.toVec 4 (Value.toBV 32) (args.getD 0 .void)) (Value.toVec 4 (Value.toBV 32) (args.getD 1 .void))) :=
  answer_at gen_names 17 rfl args
@[local air_sem] theorem gen_at_18 (args : List Value) : gen "vectors.vMinMax" args =
    StateT.lift ((fun v => (Value.ofVec (Value.int true 32) v)) <$> Vectors.vMinMax (Value.toVec 4 (Value.toBV 32) (args.getD 0 .void)) (Value.toVec 4 (Value.toBV 32) (args.getD 1 .void))) :=
  answer_at gen_names 18 rfl args
@[local air_sem] theorem gen_at_19 (args : List Value) : gen "vectors.vNarrow" args =
    StateT.lift ((fun v => (Value.ofVec (Value.int true 16) v)) <$> Vectors.vNarrow (Value.toVec 4 (Value.toBV 32) (args.getD 0 .void))) :=
  answer_at gen_names 19 rfl args
@[local air_sem] theorem gen_at_20 (args : List Value) : gen "vectors.vShift" args =
    StateT.lift ((fun v => (Value.ofVec (Value.int false 32) v)) <$> Vectors.vShift (Value.toVec 4 (Value.toBV 32) (args.getD 0 .void)) (Value.toVec 4 (Value.toBV 32) (args.getD 1 .void))) :=
  answer_at gen_names 20 rfl args
@[local air_sem] theorem gen_at_21 (args : List Value) : gen "vectors.xorLanes" args =
    StateT.lift ((fun v => (Value.int false 32 v)) <$> Vectors.xorLanes (Value.toVec 4 (Value.toBV 32) (args.getD 0 .void))) :=
  answer_at gen_names 21 rfl args

/-- `vectors.addTo`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem addTo_step (call : Oracle) (p0 : Zig.Ptr) (p1 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (execFunc program call air_addTo [(Value.ptr p0), (Value.ofVec (Value.int false 32) p1)]).run m =
      (fun r => (Value.void, r.2)) <$> (Vectors.addTo p0 p1).run m := by
  conv => rhs; rw [Vectors.addTo]
  simp (maxSteps := 2000000) only [air_sem, policy_addTo, entry_addTo, frame_addTo, source_0]

theorem addTo_fix (args : List Value)
    (h : argsOk air_addTo air_addTo.params.toList args = true) :
    execFunc program gen air_addTo args = gen "vectors.addTo" args := by
  replace h : argsOk air_addTo [0, 1] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain ⟨v1, args, rfl, h1, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOk (.ptr "one" false 1) v0 = true := h0
  rw [valOk_ptr (hs := by decide) h0]
  replace h1 : valOkIn air_addTo (air_addTo.types.size + 1) 1 v1 = true := h1
  rw [(air_addTo_typed1 4).inv _ h1]
  refine StateT.ext fun m => ?_
  rw [addTo_step gen v0.toPtr (Value.toVec 4 (Value.toBV 32) v1)]
  simp only [air_sem]

/-- `vectors.andLanes`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem andLanes_step (call : Oracle) (p0 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (execFunc program call air_andLanes [(Value.ofVec (Value.int false 32) p0)]).run m =
      (fun v => ((Value.int false 32 v), m)) <$> Vectors.andLanes p0 := by
  conv => rhs; rw [Vectors.andLanes]
  simp (maxSteps := 2000000) only [air_sem, policy_andLanes, entry_andLanes, frame_andLanes, source_1]

theorem andLanes_fix (args : List Value)
    (h : argsOk air_andLanes air_andLanes.params.toList args = true) :
    execFunc program gen air_andLanes args = gen "vectors.andLanes" args := by
  replace h : argsOk air_andLanes [0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOkIn air_andLanes (air_andLanes.types.size + 1) 0 v0 = true := h0
  rw [(air_andLanes_typed0 3).inv _ h0]
  refine StateT.ext fun m => ?_
  rw [andLanes_step gen (Value.toVec 4 (Value.toBV 32) v0)]
  simp only [air_sem]

/-- `vectors.checkedAdd`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem checkedAdd_step (call : Oracle) (p0 : Zig.Vec (BitVec 32) 4) (p1 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (execFunc program call air_checkedAdd [(Value.ofVec (Value.int false 32) p0), (Value.ofVec (Value.int false 32) p1)]).run m =
      (fun v => ((Value.ofVec (Value.int false 32) v), m)) <$> Vectors.checkedAdd p0 p1 := by
  conv => rhs; rw [Vectors.checkedAdd]
  simp (maxSteps := 2000000) only [air_sem, policy_checkedAdd, entry_checkedAdd, frame_checkedAdd, source_2]

theorem checkedAdd_fix (args : List Value)
    (h : argsOk air_checkedAdd air_checkedAdd.params.toList args = true) :
    execFunc program gen air_checkedAdd args = gen "vectors.checkedAdd" args := by
  replace h : argsOk air_checkedAdd [0, 0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain ⟨v1, args, rfl, h1, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOkIn air_checkedAdd (air_checkedAdd.types.size + 1) 0 v0 = true := h0
  rw [(air_checkedAdd_typed0 3).inv _ h0]
  replace h1 : valOkIn air_checkedAdd (air_checkedAdd.types.size + 1) 0 v1 = true := h1
  rw [(air_checkedAdd_typed0 3).inv _ h1]
  refine StateT.ext fun m => ?_
  rw [checkedAdd_step gen (Value.toVec 4 (Value.toBV 32) v0) (Value.toVec 4 (Value.toBV 32) v1)]
  simp only [air_sem]

/-- `vectors.interleave`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem interleave_step (call : Oracle) (p0 : Zig.Vec (BitVec 32) 4) (p1 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (execFunc program call air_interleave [(Value.ofVec (Value.int false 32) p0), (Value.ofVec (Value.int false 32) p1)]).run m =
      (fun v => ((Value.ofVec (Value.int false 32) v), m)) <$> Vectors.interleave p0 p1 := by
  conv => rhs; rw [Vectors.interleave]
  simp (maxSteps := 2000000) only [air_sem, policy_interleave, entry_interleave, frame_interleave, source_6]

theorem interleave_fix (args : List Value)
    (h : argsOk air_interleave air_interleave.params.toList args = true) :
    execFunc program gen air_interleave args = gen "vectors.interleave" args := by
  replace h : argsOk air_interleave [0, 0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain ⟨v1, args, rfl, h1, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOkIn air_interleave (air_interleave.types.size + 1) 0 v0 = true := h0
  rw [(air_interleave_typed0 3).inv _ h0]
  replace h1 : valOkIn air_interleave (air_interleave.types.size + 1) 0 v1 = true := h1
  rw [(air_interleave_typed0 3).inv _ h1]
  refine StateT.ext fun m => ?_
  rw [interleave_step gen (Value.toVec 4 (Value.toBV 32) v0) (Value.toVec 4 (Value.toBV 32) v1)]
  simp only [air_sem]

/-- `vectors.maxLane`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem maxLane_step (call : Oracle) (p0 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (execFunc program call air_maxLane [(Value.ofVec (Value.int true 32) p0)]).run m =
      (fun v => ((Value.int true 32 v), m)) <$> Vectors.maxLane p0 := by
  conv => rhs; rw [Vectors.maxLane]
  simp (maxSteps := 2000000) only [air_sem, policy_maxLane, entry_maxLane, frame_maxLane, source_7]

theorem maxLane_fix (args : List Value)
    (h : argsOk air_maxLane air_maxLane.params.toList args = true) :
    execFunc program gen air_maxLane args = gen "vectors.maxLane" args := by
  replace h : argsOk air_maxLane [0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOkIn air_maxLane (air_maxLane.types.size + 1) 0 v0 = true := h0
  rw [(air_maxLane_typed0 3).inv _ h0]
  refine StateT.ext fun m => ?_
  rw [maxLane_step gen (Value.toVec 4 (Value.toBV 32) v0)]
  simp only [air_sem]

/-- `vectors.minLane`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem minLane_step (call : Oracle) (p0 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (execFunc program call air_minLane [(Value.ofVec (Value.int true 32) p0)]).run m =
      (fun v => ((Value.int true 32 v), m)) <$> Vectors.minLane p0 := by
  conv => rhs; rw [Vectors.minLane]
  simp (maxSteps := 2000000) only [air_sem, policy_minLane, entry_minLane, frame_minLane, source_8]

theorem minLane_fix (args : List Value)
    (h : argsOk air_minLane air_minLane.params.toList args = true) :
    execFunc program gen air_minLane args = gen "vectors.minLane" args := by
  replace h : argsOk air_minLane [0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOkIn air_minLane (air_minLane.types.size + 1) 0 v0 = true := h0
  rw [(air_minLane_typed0 3).inv _ h0]
  refine StateT.ext fun m => ?_
  rw [minLane_step gen (Value.toVec 4 (Value.toBV 32) v0)]
  simp only [air_sem]

/-- `vectors.orLanes`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem orLanes_step (call : Oracle) (p0 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (execFunc program call air_orLanes [(Value.ofVec (Value.int false 32) p0)]).run m =
      (fun v => ((Value.int false 32 v), m)) <$> Vectors.orLanes p0 := by
  conv => rhs; rw [Vectors.orLanes]
  simp (maxSteps := 2000000) only [air_sem, policy_orLanes, entry_orLanes, frame_orLanes, source_9]

theorem orLanes_fix (args : List Value)
    (h : argsOk air_orLanes air_orLanes.params.toList args = true) :
    execFunc program gen air_orLanes args = gen "vectors.orLanes" args := by
  replace h : argsOk air_orLanes [0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOkIn air_orLanes (air_orLanes.types.size + 1) 0 v0 = true := h0
  rw [(air_orLanes_typed0 3).inv _ h0]
  refine StateT.ext fun m => ?_
  rw [orLanes_step gen (Value.toVec 4 (Value.toBV 32) v0)]
  simp only [air_sem]

/-- `vectors.pick`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem pick_step (call : Oracle) (p0 : Zig.Vec (Bool) 4) (p1 : Zig.Vec (BitVec 32) 4) (p2 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (execFunc program call air_pick [(Value.ofVec Value.bool p0), (Value.ofVec (Value.int false 32) p1), (Value.ofVec (Value.int false 32) p2)]).run m =
      (fun v => ((Value.ofVec (Value.int false 32) v), m)) <$> Vectors.pick p0 p1 p2 := by
  conv => rhs; rw [Vectors.pick]
  simp (maxSteps := 2000000) only [air_sem, policy_pick, entry_pick, frame_pick, source_10]

theorem pick_fix (args : List Value)
    (h : argsOk air_pick air_pick.params.toList args = true) :
    execFunc program gen air_pick args = gen "vectors.pick" args := by
  replace h : argsOk air_pick [0, 1, 1] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain ⟨v1, args, rfl, h1, h⟩ := argsOk_cons h
  obtain ⟨v2, args, rfl, h2, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOkIn air_pick (air_pick.types.size + 1) 0 v0 = true := h0
  rw [(air_pick_typed0 5).inv _ h0]
  replace h1 : valOkIn air_pick (air_pick.types.size + 1) 1 v1 = true := h1
  rw [(air_pick_typed1 5).inv _ h1]
  replace h2 : valOkIn air_pick (air_pick.types.size + 1) 1 v2 = true := h2
  rw [(air_pick_typed1 5).inv _ h2]
  refine StateT.ext fun m => ?_
  rw [pick_step gen (Value.toVec 4 Value.toBool v0) (Value.toVec 4 (Value.toBV 32) v1) (Value.toVec 4 (Value.toBV 32) v2)]
  simp only [air_sem]

/-- `vectors.reverse`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem reverse_step (call : Oracle) (p0 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (execFunc program call air_reverse [(Value.ofVec (Value.int false 32) p0)]).run m =
      (fun v => ((Value.ofVec (Value.int false 32) v), m)) <$> Vectors.reverse p0 := by
  conv => rhs; rw [Vectors.reverse]
  simp (maxSteps := 2000000) only [air_sem, policy_reverse, entry_reverse, frame_reverse, source_11]

theorem reverse_fix (args : List Value)
    (h : argsOk air_reverse air_reverse.params.toList args = true) :
    execFunc program gen air_reverse args = gen "vectors.reverse" args := by
  replace h : argsOk air_reverse [0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOkIn air_reverse (air_reverse.types.size + 1) 0 v0 = true := h0
  rw [(air_reverse_typed0 3).inv _ h0]
  refine StateT.ext fun m => ?_
  rw [reverse_step gen (Value.toVec 4 (Value.toBV 32) v0)]
  simp only [air_sem]

set_option maxHeartbeats 400000 in
/-- `vectors.sMod`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem sMod_step (call : Oracle) (p0 : BitVec 32) (p1 : BitVec 32) (m : Zig.Mem) :
    (execFunc program call air_sMod [(Value.int true 32 p0), (Value.int true 32 p1)]).run m =
      (fun v => ((Value.int true 32 v), m)) <$> Vectors.sMod p0 p1 := by
  conv => rhs; rw [Vectors.sMod]
  simp (maxSteps := 2000000) only [air_sMod, air_sem, policy_sMod, entry_sMod, frame_sMod, source_12, callee_0]

theorem sMod_fix (args : List Value)
    (h : argsOk air_sMod air_sMod.params.toList args = true) :
    execFunc program gen air_sMod args = gen "vectors.sMod" args := by
  replace h : argsOk air_sMod [0, 0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain ⟨v1, args, rfl, h1, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOk (.int true 32) v0 = true := h0
  rw [valOk_int h0]
  replace h1 : valOk (.int true 32) v1 = true := h1
  rw [valOk_int h1]
  refine StateT.ext fun m => ?_
  rw [sMod_step gen (v0.toBV 32) (v1.toBV 32)]
  simp only [air_sem]

set_option maxHeartbeats 400000 in
/-- `vectors.sRem`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem sRem_step (call : Oracle) (p0 : BitVec 32) (p1 : BitVec 32) (m : Zig.Mem) :
    (execFunc program call air_sRem [(Value.int true 32 p0), (Value.int true 32 p1)]).run m =
      (fun v => ((Value.int true 32 v), m)) <$> Vectors.sRem p0 p1 := by
  conv => rhs; rw [Vectors.sRem]
  simp (maxSteps := 2000000) only [air_sRem, air_sem, policy_sRem, entry_sRem, frame_sRem, source_13, callee_0]

theorem sRem_fix (args : List Value)
    (h : argsOk air_sRem air_sRem.params.toList args = true) :
    execFunc program gen air_sRem args = gen "vectors.sRem" args := by
  replace h : argsOk air_sRem [0, 0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain ⟨v1, args, rfl, h1, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOk (.int true 32) v0 = true := h0
  rw [valOk_int h0]
  replace h1 : valOk (.int true 32) v1 = true := h1
  rw [valOk_int h1]
  refine StateT.ext fun m => ?_
  rw [sRem_step gen (v0.toBV 32) (v1.toBV 32)]
  simp only [air_sem]

/-- `vectors.satAdd`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem satAdd_step (call : Oracle) (p0 : Zig.Vec (BitVec 32) 4) (p1 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (execFunc program call air_satAdd [(Value.ofVec (Value.int false 32) p0), (Value.ofVec (Value.int false 32) p1)]).run m =
      (fun v => ((Value.ofVec (Value.int false 32) v), m)) <$> Vectors.satAdd p0 p1 := by
  conv => rhs; rw [Vectors.satAdd]
  simp (maxSteps := 2000000) only [air_sem, policy_satAdd, entry_satAdd, frame_satAdd, source_14]

theorem satAdd_fix (args : List Value)
    (h : argsOk air_satAdd air_satAdd.params.toList args = true) :
    execFunc program gen air_satAdd args = gen "vectors.satAdd" args := by
  replace h : argsOk air_satAdd [0, 0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain ⟨v1, args, rfl, h1, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOkIn air_satAdd (air_satAdd.types.size + 1) 0 v0 = true := h0
  rw [(air_satAdd_typed0 3).inv _ h0]
  replace h1 : valOkIn air_satAdd (air_satAdd.types.size + 1) 0 v1 = true := h1
  rw [(air_satAdd_typed0 3).inv _ h1]
  refine StateT.ext fun m => ?_
  rw [satAdd_step gen (Value.toVec 4 (Value.toBV 32) v0) (Value.toVec 4 (Value.toBV 32) v1)]
  simp only [air_sem]

/-- `vectors.splatAdd`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem splatAdd_step (call : Oracle) (p0 : Zig.Vec (BitVec 32) 4) (p1 : BitVec 32) (m : Zig.Mem) :
    (execFunc program call air_splatAdd [(Value.ofVec (Value.int false 32) p0), (Value.int false 32 p1)]).run m =
      (fun v => ((Value.ofVec (Value.int false 32) v), m)) <$> Vectors.splatAdd p0 p1 := by
  conv => rhs; rw [Vectors.splatAdd]
  simp (maxSteps := 2000000) only [air_sem, policy_splatAdd, entry_splatAdd, frame_splatAdd, source_15]

theorem splatAdd_fix (args : List Value)
    (h : argsOk air_splatAdd air_splatAdd.params.toList args = true) :
    execFunc program gen air_splatAdd args = gen "vectors.splatAdd" args := by
  replace h : argsOk air_splatAdd [0, 1] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain ⟨v1, args, rfl, h1, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOkIn air_splatAdd (air_splatAdd.types.size + 1) 0 v0 = true := h0
  rw [(air_splatAdd_typed0 3).inv _ h0]
  replace h1 : valOk (.int false 32) v1 = true := h1
  rw [valOk_int h1]
  refine StateT.ext fun m => ?_
  rw [splatAdd_step gen (Value.toVec 4 (Value.toBV 32) v0) (v1.toBV 32)]
  simp only [air_sem]

/-- `vectors.uDotWrap`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem uDotWrap_step (call : Oracle) (p0 : Zig.Vec (BitVec 32) 4) (p1 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (execFunc program call air_uDotWrap [(Value.ofVec (Value.int false 32) p0), (Value.ofVec (Value.int false 32) p1)]).run m =
      (fun v => ((Value.int false 32 v), m)) <$> Vectors.uDotWrap p0 p1 := by
  conv => rhs; rw [Vectors.uDotWrap]
  simp (maxSteps := 2000000) only [air_sem, policy_uDotWrap, entry_uDotWrap, frame_uDotWrap, source_17]

theorem uDotWrap_fix (args : List Value)
    (h : argsOk air_uDotWrap air_uDotWrap.params.toList args = true) :
    execFunc program gen air_uDotWrap args = gen "vectors.uDotWrap" args := by
  replace h : argsOk air_uDotWrap [0, 0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain ⟨v1, args, rfl, h1, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOkIn air_uDotWrap (air_uDotWrap.types.size + 1) 0 v0 = true := h0
  rw [(air_uDotWrap_typed0 3).inv _ h0]
  replace h1 : valOkIn air_uDotWrap (air_uDotWrap.types.size + 1) 0 v1 = true := h1
  rw [(air_uDotWrap_typed0 3).inv _ h1]
  refine StateT.ext fun m => ?_
  rw [uDotWrap_step gen (Value.toVec 4 (Value.toBV 32) v0) (Value.toVec 4 (Value.toBV 32) v1)]
  simp only [air_sem]

/-- `vectors.uMinLane`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem uMinLane_step (call : Oracle) (p0 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (execFunc program call air_uMinLane [(Value.ofVec (Value.int false 32) p0)]).run m =
      (fun v => ((Value.int false 32 v), m)) <$> Vectors.uMinLane p0 := by
  conv => rhs; rw [Vectors.uMinLane]
  simp (maxSteps := 2000000) only [air_sem, policy_uMinLane, entry_uMinLane, frame_uMinLane, source_18]

theorem uMinLane_fix (args : List Value)
    (h : argsOk air_uMinLane air_uMinLane.params.toList args = true) :
    execFunc program gen air_uMinLane args = gen "vectors.uMinLane" args := by
  replace h : argsOk air_uMinLane [0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOkIn air_uMinLane (air_uMinLane.types.size + 1) 0 v0 = true := h0
  rw [(air_uMinLane_typed0 3).inv _ h0]
  refine StateT.ext fun m => ?_
  rw [uMinLane_step gen (Value.toVec 4 (Value.toBV 32) v0)]
  simp only [air_sem]

/-- `vectors.vAbs`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem vAbs_step (call : Oracle) (p0 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (execFunc program call air_vAbs [(Value.ofVec (Value.int true 32) p0)]).run m =
      (fun v => ((Value.ofVec (Value.int false 32) v), m)) <$> Vectors.vAbs p0 := by
  conv => rhs; rw [Vectors.vAbs]
  simp (maxSteps := 2000000) only [air_sem, policy_vAbs, entry_vAbs, frame_vAbs, source_19]

theorem vAbs_fix (args : List Value)
    (h : argsOk air_vAbs air_vAbs.params.toList args = true) :
    execFunc program gen air_vAbs args = gen "vectors.vAbs" args := by
  replace h : argsOk air_vAbs [0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOkIn air_vAbs (air_vAbs.types.size + 1) 0 v0 = true := h0
  rw [(air_vAbs_typed0 5).inv _ h0]
  refine StateT.ext fun m => ?_
  rw [vAbs_step gen (Value.toVec 4 (Value.toBV 32) v0)]
  simp only [air_sem]

/-- `vectors.vBits`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem vBits_step (call : Oracle) (p0 : Zig.Vec (BitVec 32) 4) (p1 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (execFunc program call air_vBits [(Value.ofVec (Value.int false 32) p0), (Value.ofVec (Value.int false 32) p1)]).run m =
      (fun v => ((Value.ofVec (Value.int false 32) v), m)) <$> Vectors.vBits p0 p1 := by
  conv => rhs; rw [Vectors.vBits]
  simp (maxSteps := 2000000) only [air_sem, policy_vBits, entry_vBits, frame_vBits, source_20]

theorem vBits_fix (args : List Value)
    (h : argsOk air_vBits air_vBits.params.toList args = true) :
    execFunc program gen air_vBits args = gen "vectors.vBits" args := by
  replace h : argsOk air_vBits [0, 0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain ⟨v1, args, rfl, h1, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOkIn air_vBits (air_vBits.types.size + 1) 0 v0 = true := h0
  rw [(air_vBits_typed0 3).inv _ h0]
  replace h1 : valOkIn air_vBits (air_vBits.types.size + 1) 0 v1 = true := h1
  rw [(air_vBits_typed0 3).inv _ h1]
  refine StateT.ext fun m => ?_
  rw [vBits_step gen (Value.toVec 4 (Value.toBV 32) v0) (Value.toVec 4 (Value.toBV 32) v1)]
  simp only [air_sem]

/-- `vectors.vLess`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem vLess_step (call : Oracle) (p0 : Zig.Vec (BitVec 32) 4) (p1 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (execFunc program call air_vLess [(Value.ofVec (Value.int true 32) p0), (Value.ofVec (Value.int true 32) p1)]).run m =
      (fun v => ((Value.ofVec (Value.int true 32) v), m)) <$> Vectors.vLess p0 p1 := by
  conv => rhs; rw [Vectors.vLess]
  simp (maxSteps := 2000000) only [air_sem, policy_vLess, entry_vLess, frame_vLess, source_22]

theorem vLess_fix (args : List Value)
    (h : argsOk air_vLess air_vLess.params.toList args = true) :
    execFunc program gen air_vLess args = gen "vectors.vLess" args := by
  replace h : argsOk air_vLess [0, 0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain ⟨v1, args, rfl, h1, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOkIn air_vLess (air_vLess.types.size + 1) 0 v0 = true := h0
  rw [(air_vLess_typed0 5).inv _ h0]
  replace h1 : valOkIn air_vLess (air_vLess.types.size + 1) 0 v1 = true := h1
  rw [(air_vLess_typed0 5).inv _ h1]
  refine StateT.ext fun m => ?_
  rw [vLess_step gen (Value.toVec 4 (Value.toBV 32) v0) (Value.toVec 4 (Value.toBV 32) v1)]
  simp only [air_sem]

/-- `vectors.vMinMax`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem vMinMax_step (call : Oracle) (p0 : Zig.Vec (BitVec 32) 4) (p1 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (execFunc program call air_vMinMax [(Value.ofVec (Value.int true 32) p0), (Value.ofVec (Value.int true 32) p1)]).run m =
      (fun v => ((Value.ofVec (Value.int true 32) v), m)) <$> Vectors.vMinMax p0 p1 := by
  conv => rhs; rw [Vectors.vMinMax]
  simp (maxSteps := 2000000) only [air_sem, policy_vMinMax, entry_vMinMax, frame_vMinMax, source_23]

theorem vMinMax_fix (args : List Value)
    (h : argsOk air_vMinMax air_vMinMax.params.toList args = true) :
    execFunc program gen air_vMinMax args = gen "vectors.vMinMax" args := by
  replace h : argsOk air_vMinMax [0, 0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain ⟨v1, args, rfl, h1, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOkIn air_vMinMax (air_vMinMax.types.size + 1) 0 v0 = true := h0
  rw [(air_vMinMax_typed0 3).inv _ h0]
  replace h1 : valOkIn air_vMinMax (air_vMinMax.types.size + 1) 0 v1 = true := h1
  rw [(air_vMinMax_typed0 3).inv _ h1]
  refine StateT.ext fun m => ?_
  rw [vMinMax_step gen (Value.toVec 4 (Value.toBV 32) v0) (Value.toVec 4 (Value.toBV 32) v1)]
  simp only [air_sem]

/-- `vectors.vNarrow`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem vNarrow_step (call : Oracle) (p0 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (execFunc program call air_vNarrow [(Value.ofVec (Value.int true 32) p0)]).run m =
      (fun v => ((Value.ofVec (Value.int true 16) v), m)) <$> Vectors.vNarrow p0 := by
  conv => rhs; rw [Vectors.vNarrow]
  simp (maxSteps := 2000000) only [air_sem, policy_vNarrow, entry_vNarrow, frame_vNarrow, source_25]

theorem vNarrow_fix (args : List Value)
    (h : argsOk air_vNarrow air_vNarrow.params.toList args = true) :
    execFunc program gen air_vNarrow args = gen "vectors.vNarrow" args := by
  replace h : argsOk air_vNarrow [0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOkIn air_vNarrow (air_vNarrow.types.size + 1) 0 v0 = true := h0
  rw [(air_vNarrow_typed0 5).inv _ h0]
  refine StateT.ext fun m => ?_
  rw [vNarrow_step gen (Value.toVec 4 (Value.toBV 32) v0)]
  simp only [air_sem]

/-- `vectors.vShift`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem vShift_step (call : Oracle) (p0 : Zig.Vec (BitVec 32) 4) (p1 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (execFunc program call air_vShift [(Value.ofVec (Value.int false 32) p0), (Value.ofVec (Value.int false 32) p1)]).run m =
      (fun v => ((Value.ofVec (Value.int false 32) v), m)) <$> Vectors.vShift p0 p1 := by
  conv => rhs; rw [Vectors.vShift]
  simp (maxSteps := 2000000) only [air_sem, policy_vShift, entry_vShift, frame_vShift, source_28]

theorem vShift_fix (args : List Value)
    (h : argsOk air_vShift air_vShift.params.toList args = true) :
    execFunc program gen air_vShift args = gen "vectors.vShift" args := by
  replace h : argsOk air_vShift [0, 0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain ⟨v1, args, rfl, h1, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOkIn air_vShift (air_vShift.types.size + 1) 0 v0 = true := h0
  rw [(air_vShift_typed0 5).inv _ h0]
  replace h1 : valOkIn air_vShift (air_vShift.types.size + 1) 0 v1 = true := h1
  rw [(air_vShift_typed0 5).inv _ h1]
  refine StateT.ext fun m => ?_
  rw [vShift_step gen (Value.toVec 4 (Value.toBV 32) v0) (Value.toVec 4 (Value.toBV 32) v1)]
  simp only [air_sem]

/-- `vectors.xorLanes`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem xorLanes_step (call : Oracle) (p0 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (execFunc program call air_xorLanes [(Value.ofVec (Value.int false 32) p0)]).run m =
      (fun v => ((Value.int false 32 v), m)) <$> Vectors.xorLanes p0 := by
  conv => rhs; rw [Vectors.xorLanes]
  simp (maxSteps := 2000000) only [air_sem, policy_xorLanes, entry_xorLanes, frame_xorLanes, source_30]

theorem xorLanes_fix (args : List Value)
    (h : argsOk air_xorLanes air_xorLanes.params.toList args = true) :
    execFunc program gen air_xorLanes args = gen "vectors.xorLanes" args := by
  replace h : argsOk air_xorLanes [0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOkIn air_xorLanes (air_xorLanes.types.size + 1) 0 v0 = true := h0
  rw [(air_xorLanes_typed0 3).inv _ h0]
  refine StateT.ext fun m => ?_
  rw [xorLanes_step gen (Value.toVec 4 (Value.toBV 32) v0)]
  simp only [air_sem]

/-- The generated program satisfies every certified function's AIR equation. -/
theorem gen_fixpoint : Fixpoint program gen table :=
  ⟨(by intro f args hp ha; rw [lookup_addTo] at hp; cases hp; exact addTo_fix args ha), (by intro f args hp ha; rw [lookup_andLanes] at hp; cases hp; exact andLanes_fix args ha), (by intro f args hp ha; rw [lookup_checkedAdd] at hp; cases hp; exact checkedAdd_fix args ha), (by intro f args hp ha; rw [lookup_interleave] at hp; cases hp; exact interleave_fix args ha), (by intro f args hp ha; rw [lookup_maxLane] at hp; cases hp; exact maxLane_fix args ha), (by intro f args hp ha; rw [lookup_minLane] at hp; cases hp; exact minLane_fix args ha), (by intro f args hp ha; rw [lookup_orLanes] at hp; cases hp; exact orLanes_fix args ha), (by intro f args hp ha; rw [lookup_pick] at hp; cases hp; exact pick_fix args ha), (by intro f args hp ha; rw [lookup_reverse] at hp; cases hp; exact reverse_fix args ha), (by intro f args hp ha; rw [lookup_sMod] at hp; cases hp; exact sMod_fix args ha), (by intro f args hp ha; rw [lookup_sRem] at hp; cases hp; exact sRem_fix args ha), (by intro f args hp ha; rw [lookup_satAdd] at hp; cases hp; exact satAdd_fix args ha), (by intro f args hp ha; rw [lookup_splatAdd] at hp; cases hp; exact splatAdd_fix args ha), (by intro f args hp ha; rw [lookup_uDotWrap] at hp; cases hp; exact uDotWrap_fix args ha), (by intro f args hp ha; rw [lookup_uMinLane] at hp; cases hp; exact uMinLane_fix args ha), (by intro f args hp ha; rw [lookup_vAbs] at hp; cases hp; exact vAbs_fix args ha), (by intro f args hp ha; rw [lookup_vBits] at hp; cases hp; exact vBits_fix args ha), (by intro f args hp ha; rw [lookup_vLess] at hp; cases hp; exact vLess_fix args ha), (by intro f args hp ha; rw [lookup_vMinMax] at hp; cases hp; exact vMinMax_fix args ha), (by intro f args hp ha; rw [lookup_vNarrow] at hp; cases hp; exact vNarrow_fix args ha), (by intro f args hp ha; rw [lookup_vShift] at hp; cases hp; exact vShift_fix args ha), (by intro f args hp ha; rw [lookup_xorLanes] at hp; cases hp; exact xorLanes_fix args ha), trivial⟩

/-- The AIR semantics restricted to the certified names, using the complete original
program's lookup and cost policy, is below the
generated program: every terminating AIR behaviour is the generated definition's. -/
theorem run_le_gen : Lean.Order.PartialOrder.rel (runOn program table) gen :=
  run_le_of_table gen_fixpoint

/-- `vectors.addTo` makes no certified call: its AIR semantics equals the generated definition. -/
theorem addTo_run (p0 : Zig.Ptr) (p1 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (runOn program table "vectors.addTo" [(Value.ptr p0), (Value.ofVec (Value.int false 32) p1)]).run m =
      (fun r => (Value.void, r.2)) <$> (Vectors.addTo p0 p1).run m := by
  rw [runOn_of_lookup (by decide) lookup_addTo]
  exact addTo_step _ p0 p1 m

theorem addTo_complete (p0 : Zig.Ptr) (p1 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun r => (Value.void, r.2)) <$> (Vectors.addTo p0 p1).run m)
      ((runOn program table "vectors.addTo" [(Value.ptr p0), (Value.ofVec (Value.int false 32) p1)]).run m) :=
  rel_of_eq (addTo_run p0 p1 m).symm

/-- `vectors.andLanes` makes no certified call: its AIR semantics equals the generated definition. -/
theorem andLanes_run (p0 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (runOn program table "vectors.andLanes" [(Value.ofVec (Value.int false 32) p0)]).run m =
      (fun v => ((Value.int false 32 v), m)) <$> Vectors.andLanes p0 := by
  rw [runOn_of_lookup (by decide) lookup_andLanes]
  exact andLanes_step _ p0 m

theorem andLanes_complete (p0 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun v => ((Value.int false 32 v), m)) <$> Vectors.andLanes p0)
      ((runOn program table "vectors.andLanes" [(Value.ofVec (Value.int false 32) p0)]).run m) :=
  rel_of_eq (andLanes_run p0 m).symm

/-- `vectors.checkedAdd` makes no certified call: its AIR semantics equals the generated definition. -/
theorem checkedAdd_run (p0 : Zig.Vec (BitVec 32) 4) (p1 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (runOn program table "vectors.checkedAdd" [(Value.ofVec (Value.int false 32) p0), (Value.ofVec (Value.int false 32) p1)]).run m =
      (fun v => ((Value.ofVec (Value.int false 32) v), m)) <$> Vectors.checkedAdd p0 p1 := by
  rw [runOn_of_lookup (by decide) lookup_checkedAdd]
  exact checkedAdd_step _ p0 p1 m

theorem checkedAdd_complete (p0 : Zig.Vec (BitVec 32) 4) (p1 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun v => ((Value.ofVec (Value.int false 32) v), m)) <$> Vectors.checkedAdd p0 p1)
      ((runOn program table "vectors.checkedAdd" [(Value.ofVec (Value.int false 32) p0), (Value.ofVec (Value.int false 32) p1)]).run m) :=
  rel_of_eq (checkedAdd_run p0 p1 m).symm

/-- `vectors.interleave` makes no certified call: its AIR semantics equals the generated definition. -/
theorem interleave_run (p0 : Zig.Vec (BitVec 32) 4) (p1 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (runOn program table "vectors.interleave" [(Value.ofVec (Value.int false 32) p0), (Value.ofVec (Value.int false 32) p1)]).run m =
      (fun v => ((Value.ofVec (Value.int false 32) v), m)) <$> Vectors.interleave p0 p1 := by
  rw [runOn_of_lookup (by decide) lookup_interleave]
  exact interleave_step _ p0 p1 m

theorem interleave_complete (p0 : Zig.Vec (BitVec 32) 4) (p1 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun v => ((Value.ofVec (Value.int false 32) v), m)) <$> Vectors.interleave p0 p1)
      ((runOn program table "vectors.interleave" [(Value.ofVec (Value.int false 32) p0), (Value.ofVec (Value.int false 32) p1)]).run m) :=
  rel_of_eq (interleave_run p0 p1 m).symm

/-- `vectors.maxLane` makes no certified call: its AIR semantics equals the generated definition. -/
theorem maxLane_run (p0 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (runOn program table "vectors.maxLane" [(Value.ofVec (Value.int true 32) p0)]).run m =
      (fun v => ((Value.int true 32 v), m)) <$> Vectors.maxLane p0 := by
  rw [runOn_of_lookup (by decide) lookup_maxLane]
  exact maxLane_step _ p0 m

theorem maxLane_complete (p0 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun v => ((Value.int true 32 v), m)) <$> Vectors.maxLane p0)
      ((runOn program table "vectors.maxLane" [(Value.ofVec (Value.int true 32) p0)]).run m) :=
  rel_of_eq (maxLane_run p0 m).symm

/-- `vectors.minLane` makes no certified call: its AIR semantics equals the generated definition. -/
theorem minLane_run (p0 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (runOn program table "vectors.minLane" [(Value.ofVec (Value.int true 32) p0)]).run m =
      (fun v => ((Value.int true 32 v), m)) <$> Vectors.minLane p0 := by
  rw [runOn_of_lookup (by decide) lookup_minLane]
  exact minLane_step _ p0 m

theorem minLane_complete (p0 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun v => ((Value.int true 32 v), m)) <$> Vectors.minLane p0)
      ((runOn program table "vectors.minLane" [(Value.ofVec (Value.int true 32) p0)]).run m) :=
  rel_of_eq (minLane_run p0 m).symm

/-- `vectors.orLanes` makes no certified call: its AIR semantics equals the generated definition. -/
theorem orLanes_run (p0 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (runOn program table "vectors.orLanes" [(Value.ofVec (Value.int false 32) p0)]).run m =
      (fun v => ((Value.int false 32 v), m)) <$> Vectors.orLanes p0 := by
  rw [runOn_of_lookup (by decide) lookup_orLanes]
  exact orLanes_step _ p0 m

theorem orLanes_complete (p0 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun v => ((Value.int false 32 v), m)) <$> Vectors.orLanes p0)
      ((runOn program table "vectors.orLanes" [(Value.ofVec (Value.int false 32) p0)]).run m) :=
  rel_of_eq (orLanes_run p0 m).symm

/-- `vectors.pick` makes no certified call: its AIR semantics equals the generated definition. -/
theorem pick_run (p0 : Zig.Vec (Bool) 4) (p1 : Zig.Vec (BitVec 32) 4) (p2 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (runOn program table "vectors.pick" [(Value.ofVec Value.bool p0), (Value.ofVec (Value.int false 32) p1), (Value.ofVec (Value.int false 32) p2)]).run m =
      (fun v => ((Value.ofVec (Value.int false 32) v), m)) <$> Vectors.pick p0 p1 p2 := by
  rw [runOn_of_lookup (by decide) lookup_pick]
  exact pick_step _ p0 p1 p2 m

theorem pick_complete (p0 : Zig.Vec (Bool) 4) (p1 : Zig.Vec (BitVec 32) 4) (p2 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun v => ((Value.ofVec (Value.int false 32) v), m)) <$> Vectors.pick p0 p1 p2)
      ((runOn program table "vectors.pick" [(Value.ofVec Value.bool p0), (Value.ofVec (Value.int false 32) p1), (Value.ofVec (Value.int false 32) p2)]).run m) :=
  rel_of_eq (pick_run p0 p1 p2 m).symm

/-- `vectors.reverse` makes no certified call: its AIR semantics equals the generated definition. -/
theorem reverse_run (p0 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (runOn program table "vectors.reverse" [(Value.ofVec (Value.int false 32) p0)]).run m =
      (fun v => ((Value.ofVec (Value.int false 32) v), m)) <$> Vectors.reverse p0 := by
  rw [runOn_of_lookup (by decide) lookup_reverse]
  exact reverse_step _ p0 m

theorem reverse_complete (p0 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun v => ((Value.ofVec (Value.int false 32) v), m)) <$> Vectors.reverse p0)
      ((runOn program table "vectors.reverse" [(Value.ofVec (Value.int false 32) p0)]).run m) :=
  rel_of_eq (reverse_run p0 m).symm

/-- `vectors.sMod` makes no certified call: its AIR semantics equals the generated definition. -/
theorem sMod_run (p0 : BitVec 32) (p1 : BitVec 32) (m : Zig.Mem) :
    (runOn program table "vectors.sMod" [(Value.int true 32 p0), (Value.int true 32 p1)]).run m =
      (fun v => ((Value.int true 32 v), m)) <$> Vectors.sMod p0 p1 := by
  rw [runOn_of_lookup (by decide) lookup_sMod]
  exact sMod_step _ p0 p1 m

theorem sMod_complete (p0 : BitVec 32) (p1 : BitVec 32) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun v => ((Value.int true 32 v), m)) <$> Vectors.sMod p0 p1)
      ((runOn program table "vectors.sMod" [(Value.int true 32 p0), (Value.int true 32 p1)]).run m) :=
  rel_of_eq (sMod_run p0 p1 m).symm

/-- `vectors.sRem` makes no certified call: its AIR semantics equals the generated definition. -/
theorem sRem_run (p0 : BitVec 32) (p1 : BitVec 32) (m : Zig.Mem) :
    (runOn program table "vectors.sRem" [(Value.int true 32 p0), (Value.int true 32 p1)]).run m =
      (fun v => ((Value.int true 32 v), m)) <$> Vectors.sRem p0 p1 := by
  rw [runOn_of_lookup (by decide) lookup_sRem]
  exact sRem_step _ p0 p1 m

theorem sRem_complete (p0 : BitVec 32) (p1 : BitVec 32) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun v => ((Value.int true 32 v), m)) <$> Vectors.sRem p0 p1)
      ((runOn program table "vectors.sRem" [(Value.int true 32 p0), (Value.int true 32 p1)]).run m) :=
  rel_of_eq (sRem_run p0 p1 m).symm

/-- `vectors.satAdd` makes no certified call: its AIR semantics equals the generated definition. -/
theorem satAdd_run (p0 : Zig.Vec (BitVec 32) 4) (p1 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (runOn program table "vectors.satAdd" [(Value.ofVec (Value.int false 32) p0), (Value.ofVec (Value.int false 32) p1)]).run m =
      (fun v => ((Value.ofVec (Value.int false 32) v), m)) <$> Vectors.satAdd p0 p1 := by
  rw [runOn_of_lookup (by decide) lookup_satAdd]
  exact satAdd_step _ p0 p1 m

theorem satAdd_complete (p0 : Zig.Vec (BitVec 32) 4) (p1 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun v => ((Value.ofVec (Value.int false 32) v), m)) <$> Vectors.satAdd p0 p1)
      ((runOn program table "vectors.satAdd" [(Value.ofVec (Value.int false 32) p0), (Value.ofVec (Value.int false 32) p1)]).run m) :=
  rel_of_eq (satAdd_run p0 p1 m).symm

/-- `vectors.splatAdd` makes no certified call: its AIR semantics equals the generated definition. -/
theorem splatAdd_run (p0 : Zig.Vec (BitVec 32) 4) (p1 : BitVec 32) (m : Zig.Mem) :
    (runOn program table "vectors.splatAdd" [(Value.ofVec (Value.int false 32) p0), (Value.int false 32 p1)]).run m =
      (fun v => ((Value.ofVec (Value.int false 32) v), m)) <$> Vectors.splatAdd p0 p1 := by
  rw [runOn_of_lookup (by decide) lookup_splatAdd]
  exact splatAdd_step _ p0 p1 m

theorem splatAdd_complete (p0 : Zig.Vec (BitVec 32) 4) (p1 : BitVec 32) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun v => ((Value.ofVec (Value.int false 32) v), m)) <$> Vectors.splatAdd p0 p1)
      ((runOn program table "vectors.splatAdd" [(Value.ofVec (Value.int false 32) p0), (Value.int false 32 p1)]).run m) :=
  rel_of_eq (splatAdd_run p0 p1 m).symm

/-- `vectors.uDotWrap` makes no certified call: its AIR semantics equals the generated definition. -/
theorem uDotWrap_run (p0 : Zig.Vec (BitVec 32) 4) (p1 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (runOn program table "vectors.uDotWrap" [(Value.ofVec (Value.int false 32) p0), (Value.ofVec (Value.int false 32) p1)]).run m =
      (fun v => ((Value.int false 32 v), m)) <$> Vectors.uDotWrap p0 p1 := by
  rw [runOn_of_lookup (by decide) lookup_uDotWrap]
  exact uDotWrap_step _ p0 p1 m

theorem uDotWrap_complete (p0 : Zig.Vec (BitVec 32) 4) (p1 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun v => ((Value.int false 32 v), m)) <$> Vectors.uDotWrap p0 p1)
      ((runOn program table "vectors.uDotWrap" [(Value.ofVec (Value.int false 32) p0), (Value.ofVec (Value.int false 32) p1)]).run m) :=
  rel_of_eq (uDotWrap_run p0 p1 m).symm

/-- `vectors.uMinLane` makes no certified call: its AIR semantics equals the generated definition. -/
theorem uMinLane_run (p0 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (runOn program table "vectors.uMinLane" [(Value.ofVec (Value.int false 32) p0)]).run m =
      (fun v => ((Value.int false 32 v), m)) <$> Vectors.uMinLane p0 := by
  rw [runOn_of_lookup (by decide) lookup_uMinLane]
  exact uMinLane_step _ p0 m

theorem uMinLane_complete (p0 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun v => ((Value.int false 32 v), m)) <$> Vectors.uMinLane p0)
      ((runOn program table "vectors.uMinLane" [(Value.ofVec (Value.int false 32) p0)]).run m) :=
  rel_of_eq (uMinLane_run p0 m).symm

/-- `vectors.vAbs` makes no certified call: its AIR semantics equals the generated definition. -/
theorem vAbs_run (p0 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (runOn program table "vectors.vAbs" [(Value.ofVec (Value.int true 32) p0)]).run m =
      (fun v => ((Value.ofVec (Value.int false 32) v), m)) <$> Vectors.vAbs p0 := by
  rw [runOn_of_lookup (by decide) lookup_vAbs]
  exact vAbs_step _ p0 m

theorem vAbs_complete (p0 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun v => ((Value.ofVec (Value.int false 32) v), m)) <$> Vectors.vAbs p0)
      ((runOn program table "vectors.vAbs" [(Value.ofVec (Value.int true 32) p0)]).run m) :=
  rel_of_eq (vAbs_run p0 m).symm

/-- `vectors.vBits` makes no certified call: its AIR semantics equals the generated definition. -/
theorem vBits_run (p0 : Zig.Vec (BitVec 32) 4) (p1 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (runOn program table "vectors.vBits" [(Value.ofVec (Value.int false 32) p0), (Value.ofVec (Value.int false 32) p1)]).run m =
      (fun v => ((Value.ofVec (Value.int false 32) v), m)) <$> Vectors.vBits p0 p1 := by
  rw [runOn_of_lookup (by decide) lookup_vBits]
  exact vBits_step _ p0 p1 m

theorem vBits_complete (p0 : Zig.Vec (BitVec 32) 4) (p1 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun v => ((Value.ofVec (Value.int false 32) v), m)) <$> Vectors.vBits p0 p1)
      ((runOn program table "vectors.vBits" [(Value.ofVec (Value.int false 32) p0), (Value.ofVec (Value.int false 32) p1)]).run m) :=
  rel_of_eq (vBits_run p0 p1 m).symm

/-- `vectors.vLess` makes no certified call: its AIR semantics equals the generated definition. -/
theorem vLess_run (p0 : Zig.Vec (BitVec 32) 4) (p1 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (runOn program table "vectors.vLess" [(Value.ofVec (Value.int true 32) p0), (Value.ofVec (Value.int true 32) p1)]).run m =
      (fun v => ((Value.ofVec (Value.int true 32) v), m)) <$> Vectors.vLess p0 p1 := by
  rw [runOn_of_lookup (by decide) lookup_vLess]
  exact vLess_step _ p0 p1 m

theorem vLess_complete (p0 : Zig.Vec (BitVec 32) 4) (p1 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun v => ((Value.ofVec (Value.int true 32) v), m)) <$> Vectors.vLess p0 p1)
      ((runOn program table "vectors.vLess" [(Value.ofVec (Value.int true 32) p0), (Value.ofVec (Value.int true 32) p1)]).run m) :=
  rel_of_eq (vLess_run p0 p1 m).symm

/-- `vectors.vMinMax` makes no certified call: its AIR semantics equals the generated definition. -/
theorem vMinMax_run (p0 : Zig.Vec (BitVec 32) 4) (p1 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (runOn program table "vectors.vMinMax" [(Value.ofVec (Value.int true 32) p0), (Value.ofVec (Value.int true 32) p1)]).run m =
      (fun v => ((Value.ofVec (Value.int true 32) v), m)) <$> Vectors.vMinMax p0 p1 := by
  rw [runOn_of_lookup (by decide) lookup_vMinMax]
  exact vMinMax_step _ p0 p1 m

theorem vMinMax_complete (p0 : Zig.Vec (BitVec 32) 4) (p1 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun v => ((Value.ofVec (Value.int true 32) v), m)) <$> Vectors.vMinMax p0 p1)
      ((runOn program table "vectors.vMinMax" [(Value.ofVec (Value.int true 32) p0), (Value.ofVec (Value.int true 32) p1)]).run m) :=
  rel_of_eq (vMinMax_run p0 p1 m).symm

/-- `vectors.vNarrow` makes no certified call: its AIR semantics equals the generated definition. -/
theorem vNarrow_run (p0 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (runOn program table "vectors.vNarrow" [(Value.ofVec (Value.int true 32) p0)]).run m =
      (fun v => ((Value.ofVec (Value.int true 16) v), m)) <$> Vectors.vNarrow p0 := by
  rw [runOn_of_lookup (by decide) lookup_vNarrow]
  exact vNarrow_step _ p0 m

theorem vNarrow_complete (p0 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun v => ((Value.ofVec (Value.int true 16) v), m)) <$> Vectors.vNarrow p0)
      ((runOn program table "vectors.vNarrow" [(Value.ofVec (Value.int true 32) p0)]).run m) :=
  rel_of_eq (vNarrow_run p0 m).symm

/-- `vectors.vShift` makes no certified call: its AIR semantics equals the generated definition. -/
theorem vShift_run (p0 : Zig.Vec (BitVec 32) 4) (p1 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (runOn program table "vectors.vShift" [(Value.ofVec (Value.int false 32) p0), (Value.ofVec (Value.int false 32) p1)]).run m =
      (fun v => ((Value.ofVec (Value.int false 32) v), m)) <$> Vectors.vShift p0 p1 := by
  rw [runOn_of_lookup (by decide) lookup_vShift]
  exact vShift_step _ p0 p1 m

theorem vShift_complete (p0 : Zig.Vec (BitVec 32) 4) (p1 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun v => ((Value.ofVec (Value.int false 32) v), m)) <$> Vectors.vShift p0 p1)
      ((runOn program table "vectors.vShift" [(Value.ofVec (Value.int false 32) p0), (Value.ofVec (Value.int false 32) p1)]).run m) :=
  rel_of_eq (vShift_run p0 p1 m).symm

/-- `vectors.xorLanes` makes no certified call: its AIR semantics equals the generated definition. -/
theorem xorLanes_run (p0 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (runOn program table "vectors.xorLanes" [(Value.ofVec (Value.int false 32) p0)]).run m =
      (fun v => ((Value.int false 32 v), m)) <$> Vectors.xorLanes p0 := by
  rw [runOn_of_lookup (by decide) lookup_xorLanes]
  exact xorLanes_step _ p0 m

theorem xorLanes_complete (p0 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun v => ((Value.int false 32 v), m)) <$> Vectors.xorLanes p0)
      ((runOn program table "vectors.xorLanes" [(Value.ofVec (Value.int false 32) p0)]).run m) :=
  rel_of_eq (xorLanes_run p0 m).symm

/-- The certified functions of `table` call only each other. -/
theorem closed : (table.all fun n => (program.lookup n).all fun f =>
    Walk.everyBody (callsIn (program.fnTargets f) table) f.body.toList) = true := by
  simp only [table, List.all_cons, List.all_nil, Option.all_some, Walk.everyBody, Walk.everyInst, Walk.everyCases, callsIn, air_sem, lookup_addTo, source_0, lookup_andLanes, source_1, lookup_checkedAdd, source_2, lookup_interleave, source_6, lookup_maxLane, source_7, lookup_minLane, source_8, lookup_orLanes, source_9, lookup_pick, source_10, lookup_reverse, source_11, lookup_sMod, air_sMod, source_12, callee_0, lookup_sRem, air_sRem, source_13, lookup_satAdd, source_14, lookup_splatAdd, source_15, lookup_uDotWrap, source_17, lookup_uMinLane, source_18, lookup_vAbs, source_19, lookup_vBits, source_20, lookup_vLess, source_22, lookup_vMinMax, source_23, lookup_vNarrow, source_25, lookup_vShift, source_28, lookup_xorLanes, source_30]

def typed_addTo (args : List Value) : Bool := argsOk air_addTo air_addTo.params.toList args
theorem typed_addTo_ok (p0 : Zig.Ptr) (p1 : Zig.Vec (BitVec 32) 4) : typed_addTo [(Value.ptr p0), (Value.ofVec (Value.int false 32) p1)] = true := by
  simp only [typed_addTo, air_sem]

def typed_twiceInMem (args : List Value) : Bool := argsOk air_twiceInMem air_twiceInMem.params.toList args
theorem typed_twiceInMem_ok (p0 : Zig.Vec (BitVec 32) 4) : typed_twiceInMem [(Value.ofVec (Value.int false 32) p0)] = true := by
  simp only [typed_twiceInMem, air_sem]

/-- The generated definitions as the answers to the calls of a caller in `Zig.MemM`. A slice argument
of a view function is read (`Zig.readSlice`), as the generated caller reads it. -/
def callGen : Oracle
  | "vectors.addTo", args =>
    if typed_addTo args then ((fun _ => Value.void) <$> Vectors.addTo ((args.getD 0 .void).toPtr) (Value.toVec 4 (Value.toBV 32) (args.getD 1 .void)))
    else StateT.lift stuck
  | "vectors.twiceInMem", args =>
    if typed_twiceInMem args then ((fun v => (Value.ofVec (Value.int false 32) v)) <$> Vectors.twiceInMem (Value.toVec 4 (Value.toBV 32) (args.getD 0 .void)))
    else StateT.lift stuck
  | _, _ => StateT.lift stuck

theorem callGen_addTo (p0 : Zig.Ptr) (p1 : Zig.Vec (BitVec 32) 4) :
    callGen "vectors.addTo" [(Value.ptr p0), (Value.ofVec (Value.int false 32) p1)] = ((fun _ => Value.void) <$> Vectors.addTo p0 p1) := by
  simp only [callGen, typed_addTo_ok, air_sem]

theorem callGen_twiceInMem (p0 : Zig.Vec (BitVec 32) 4) :
    callGen "vectors.twiceInMem" [(Value.ofVec (Value.int false 32) p0)] = ((fun v => (Value.ofVec (Value.int false 32) v)) <$> Vectors.twiceInMem p0) := by
  simp only [callGen, typed_twiceInMem_ok, air_sem]

/-- `vectors.addTo` answers its callers as `callGen`. -/
theorem addTo_callee : ∀ args, (run program "vectors.addTo" args) = (callGen "vectors.addTo" args) := by
  intro args
  by_cases h : typed_addTo args = true
  ·
    replace h : argsOk air_addTo [0, 1] args = true := h
    obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
    obtain ⟨v1, args, rfl, h1, h⟩ := argsOk_cons h
    obtain rfl := argsOk_nil h
    replace h0 : valOk (.ptr "one" false 1) v0 = true := h0
    rw [valOk_ptr (hs := by decide) h0]
    replace h1 : valOkIn air_addTo (air_addTo.types.size + 1) 1 v1 = true := h1
    rw [(air_addTo_typed1 4).inv _ h1]
    generalize v0.toPtr = p0
    generalize (Value.toVec 4 (Value.toBV 32) v1) = p1
    funext m
    show (run program "vectors.addTo" _).run m = (callGen "vectors.addTo" _).run m
    rw [callGen_addTo p0 p1, ← runOn_eq_run closed (by decide), addTo_run p0 p1 m]
    simp only [air_sem]
  · simp only [callGen, h, Bool.false_eq_true, ite_false]
    exact run_illTyped lookup_addTo h

set_option maxHeartbeats 400000 in
/-- `vectors.twiceInMem`: the AIR semantics of the decoded function, with `callGen` answering its calls,
equals the generated definition. -/
theorem twiceInMem_step (p0 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (execFunc program callGen air_twiceInMem [(Value.ofVec (Value.int false 32) p0)]).run m =
      (fun r => ((Value.ofVec (Value.int false 32) r.1), r.2)) <$> (Vectors.twiceInMem p0).run m := by
  conv => rhs; rw [Vectors.twiceInMem]
  simp (maxSteps := 2000000) only [air_sem, policy_twiceInMem, entry_twiceInMem, frame_twiceInMem, source_16, callee_1, bound_1, typed_addTo_ok, callGen]

theorem twiceInMem_fix (args : List Value) :
    execFunc program callGen air_twiceInMem args = callGen "vectors.twiceInMem" args := by
  by_cases h : typed_twiceInMem args = true
  ·
    replace h : argsOk air_twiceInMem [0] args = true := h
    obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
    obtain rfl := argsOk_nil h
    replace h0 : valOkIn air_twiceInMem (air_twiceInMem.types.size + 1) 0 v0 = true := h0
    rw [(air_twiceInMem_typed0 5).inv _ h0]
    refine StateT.ext fun m => ?_
    rw [twiceInMem_step (Value.toVec 4 (Value.toBV 32) v0), callGen_twiceInMem]
    simp only [air_sem]
  · simp only [callGen, h, Bool.false_eq_true, ite_false]
    rw [execFunc]
    split
    · exact absurd ‹_› h
    · rfl

theorem twiceInMem_calls : Walk.everyBody (callsIn (program.fnTargets air_twiceInMem) (["vectors.addTo"] : List String)) air_twiceInMem.body.toList = true := by
  generalize program.fnTargets air_twiceInMem = targets
  simp only [Walk.everyBody, Walk.everyInst, Walk.everyCases, callsIn, air_sem, air_twiceInMem, source_16, callee_1, bound_1]

/-- `vectors.twiceInMem` answers its callers as `callGen`. -/
theorem twiceInMem_callee : ∀ args, (run program "vectors.twiceInMem" args) = (callGen "vectors.twiceInMem" args) :=
  run_eq lookup_twiceInMem twiceInMem_calls twiceInMem_fix (by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    · exact addTo_callee
  )

/-- `vectors.twiceInMem`: the program equals the generated definition. -/
theorem twiceInMem_run (p0 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    ((run program "vectors.twiceInMem" [(Value.ofVec (Value.int false 32) p0)]).run m) = ((fun r => ((Value.ofVec (Value.int false 32) r.1), r.2)) <$> (Vectors.twiceInMem p0).run m) := by
  have h := twiceInMem_callee [(Value.ofVec (Value.int false 32) p0)]
  rw [h, callGen_twiceInMem]
  simp only [air_sem]

/-- The functions in `Zig.MemM` that are certified with their calls, by fully qualified name. -/
def callers : Table := [
  "vectors.twiceInMem"]

/-! ## The exported functions

`<f>_raw` is the theorem of `<f>` about the function before every Canon rewrite. By function:

* `vectors.addTo` raw: an equality
* `vectors.andLanes` raw: an equality
* `vectors.checkedAdd` raw: an equality
* `vectors.interleave` raw: an equality
* `vectors.maxLane` raw: an equality
* `vectors.minLane` raw: an equality
* `vectors.orLanes` raw: an equality
* `vectors.pick` raw: an equality
* `vectors.reverse` raw: an equality
* `vectors.sMod` raw: an equality
* `vectors.sRem` raw: an equality
* `vectors.satAdd` raw: an equality
* `vectors.splatAdd` raw: an equality
* `vectors.twiceInMem` raw: an equality
* `vectors.uDotWrap` raw: an equality
* `vectors.uMinLane` raw: an equality
* `vectors.vAbs` raw: an equality
* `vectors.vBits` raw: an equality
* `vectors.vLess` raw: an equality
* `vectors.vMinMax` raw: an equality
* `vectors.vNarrow` raw: an equality
* `vectors.vShift` raw: an equality
* `vectors.xorLanes` raw: an equality
-/

/-- `vectors.addTo` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_0 : Func :=
  { source_0 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 1, (.arg 1)⟩,
    ⟨2, 2, (.line 2)⟩,
    ⟨3, 1, (.load (.inst 0))⟩,
    ⟨4, 1, (.arith .add .wrap (.inst 3) (.inst 1))⟩,
    ⟨5, 2, (.store (.inst 0) (.inst 4))⟩,
    ⟨6, 3, (.ret .void)⟩] }

/-- `vectors.andLanes` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_1 : Func :=
  { source_1 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 2, (.line 2)⟩,
    ⟨2, 1, (.reduce .and (.inst 0))⟩,
    ⟨3, 2, (.line 2)⟩,
    ⟨4, 3, (.ret (.inst 2))⟩] }

/-- `vectors.checkedAdd` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_2 : Func :=
  { source_2 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 0, (.arg 1)⟩,
    ⟨2, 1, (.line 2)⟩,
    ⟨3, 0, (.arith .add .checked (.inst 0) (.inst 1))⟩,
    ⟨4, 1, (.line 2)⟩,
    ⟨5, 2, (.ret (.inst 3))⟩] }

/-- `vectors.fDot` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_3 : Func :=
  { source_3 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 0, (.arg 1)⟩,
    ⟨2, 2, (.line 2)⟩,
    ⟨3, 0, (.arith .mul .unchecked (.inst 0) (.inst 1))⟩,
    ⟨4, 1, (.reduce .add (.inst 3))⟩,
    ⟨5, 2, (.line 2)⟩,
    ⟨6, 3, (.ret (.inst 4))⟩] }

/-- `vectors.fMax` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_4 : Func :=
  { source_4 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 2, (.line 2)⟩,
    ⟨2, 1, (.reduce .max (.inst 0))⟩,
    ⟨3, 2, (.line 2)⟩,
    ⟨4, 3, (.ret (.inst 2))⟩] }

/-- `vectors.fMin` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_5 : Func :=
  { source_5 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 2, (.line 2)⟩,
    ⟨2, 1, (.reduce .min (.inst 0))⟩,
    ⟨3, 2, (.line 2)⟩,
    ⟨4, 3, (.ret (.inst 2))⟩] }

/-- `vectors.interleave` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_6 : Func :=
  { source_6 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 0, (.arg 1)⟩,
    ⟨2, 1, (.line 2)⟩,
    ⟨3, 0, (.shuffle (.inst 0) (some (.inst 1)) #[.a 0, .b 0, .a 1, .b 3])⟩,
    ⟨4, 1, (.line 2)⟩,
    ⟨5, 2, (.ret (.inst 3))⟩] }

/-- `vectors.maxLane` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_7 : Func :=
  { source_7 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 2, (.line 2)⟩,
    ⟨2, 1, (.reduce .max (.inst 0))⟩,
    ⟨3, 2, (.line 2)⟩,
    ⟨4, 3, (.ret (.inst 2))⟩] }

/-- `vectors.minLane` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_8 : Func :=
  { source_8 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 2, (.line 2)⟩,
    ⟨2, 1, (.reduce .min (.inst 0))⟩,
    ⟨3, 2, (.line 2)⟩,
    ⟨4, 3, (.ret (.inst 2))⟩] }

/-- `vectors.orLanes` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_9 : Func :=
  { source_9 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 2, (.line 2)⟩,
    ⟨2, 1, (.reduce .or (.inst 0))⟩,
    ⟨3, 2, (.line 2)⟩,
    ⟨4, 3, (.ret (.inst 2))⟩] }

/-- `vectors.pick` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_10 : Func :=
  { source_10 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 1, (.arg 1)⟩,
    ⟨2, 1, (.arg 2)⟩,
    ⟨3, 2, (.line 2)⟩,
    ⟨4, 1, (.select (.inst 0) (.inst 1) (.inst 2))⟩,
    ⟨5, 2, (.line 2)⟩,
    ⟨6, 3, (.ret (.inst 4))⟩] }

/-- `vectors.reverse` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_11 : Func :=
  { source_11 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 1, (.line 2)⟩,
    ⟨2, 0, (.shuffle (.inst 0) none #[.a 3, .a 2, .a 1, .a 0])⟩,
    ⟨3, 1, (.line 2)⟩,
    ⟨4, 2, (.ret (.inst 2))⟩] }

/-- `vectors.sMod` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_12 : Func :=
  { source_12 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 0, (.arg 1)⟩,
    ⟨2, 1, (.line 2)⟩,
    ⟨3, 2, (.cmp .ne (.inst 1) (.int 0 (0 : Int)))⟩,
    ⟨6, 1, (.block #[⟨7, 3, (.condBr (.inst 3) #[⟨8, 3, (.br 6 .void)⟩] #[⟨4, 3, (.call (.func "debug.FullPanic((function 'defaultPanic')).divideByZero" true none) #[])⟩,
    ⟨5, 3, .unreach⟩])⟩])⟩,
    ⟨9, 0, (.div .mod (.inst 0) (.inst 1))⟩,
    ⟨10, 1, (.line 2)⟩,
    ⟨11, 3, (.ret (.inst 9))⟩] }

/-- `vectors.sRem` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_13 : Func :=
  { source_13 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 0, (.arg 1)⟩,
    ⟨2, 1, (.line 2)⟩,
    ⟨3, 2, (.cmp .ne (.inst 1) (.int 0 (0 : Int)))⟩,
    ⟨6, 1, (.block #[⟨7, 3, (.condBr (.inst 3) #[⟨8, 3, (.br 6 .void)⟩] #[⟨4, 3, (.call (.func "debug.FullPanic((function 'defaultPanic')).divideByZero" true none) #[])⟩,
    ⟨5, 3, .unreach⟩])⟩])⟩,
    ⟨9, 0, (.div .rem (.inst 0) (.inst 1))⟩,
    ⟨10, 1, (.line 2)⟩,
    ⟨11, 3, (.ret (.inst 9))⟩] }

/-- `vectors.satAdd` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_14 : Func :=
  { source_14 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 0, (.arg 1)⟩,
    ⟨2, 1, (.line 2)⟩,
    ⟨3, 0, (.arith .add .sat (.inst 0) (.inst 1))⟩,
    ⟨4, 1, (.line 2)⟩,
    ⟨5, 2, (.ret (.inst 3))⟩] }

/-- `vectors.splatAdd` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_15 : Func :=
  { source_15 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 1, (.arg 1)⟩,
    ⟨2, 2, (.line 2)⟩,
    ⟨3, 0, (.splat (.inst 1))⟩,
    ⟨4, 2, (.dbg (some "k") (some (.inst 3)))⟩,
    ⟨5, 2, (.line 3)⟩,
    ⟨6, 0, (.arith .add .wrap (.inst 0) (.inst 3))⟩,
    ⟨7, 2, (.line 3)⟩,
    ⟨8, 3, (.ret (.inst 6))⟩] }

/-- `vectors.twiceInMem` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_16 : Func :=
  { source_16 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 1, (.line 2)⟩,
    ⟨2, 2, .alloc⟩,
    ⟨3, 1, (.store (.inst 2) (.inst 0))⟩,
    ⟨4, 1, (.dbg (some "acc") (some (.inst 2)))⟩,
    ⟨5, 1, (.line 3)⟩,
    ⟨6, 1, (.call (.func "vectors.addTo" false none) #[(.inst 2), (.inst 0)])⟩,
    ⟨7, 1, (.line 4)⟩,
    ⟨8, 0, (.load (.inst 2))⟩,
    ⟨9, 1, (.line 4)⟩,
    ⟨10, 4, (.ret (.inst 8))⟩] }

/-- `vectors.uDotWrap` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_17 : Func :=
  { source_17 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 0, (.arg 1)⟩,
    ⟨2, 2, (.line 2)⟩,
    ⟨3, 0, (.arith .mul .wrap (.inst 0) (.inst 1))⟩,
    ⟨4, 1, (.reduce .add (.inst 3))⟩,
    ⟨5, 2, (.line 2)⟩,
    ⟨6, 3, (.ret (.inst 4))⟩] }

/-- `vectors.uMinLane` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_18 : Func :=
  { source_18 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 2, (.line 2)⟩,
    ⟨2, 1, (.reduce .min (.inst 0))⟩,
    ⟨3, 2, (.line 2)⟩,
    ⟨4, 3, (.ret (.inst 2))⟩] }

/-- `vectors.vAbs` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_19 : Func :=
  { source_19 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 2, (.line 2)⟩,
    ⟨2, 1, (.abs (.inst 0))⟩,
    ⟨3, 2, (.line 2)⟩,
    ⟨4, 3, (.ret (.inst 2))⟩] }

/-- `vectors.vBits` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_20 : Func :=
  { source_20 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 0, (.arg 1)⟩,
    ⟨2, 1, (.line 2)⟩,
    ⟨3, 0, (.not (.inst 1))⟩,
    ⟨4, 0, (.bit .and (.inst 0) (.inst 3))⟩,
    ⟨5, 0, (.bit .or (.inst 0) (.inst 1))⟩,
    ⟨6, 0, (.bit .xor (.inst 4) (.inst 5))⟩,
    ⟨7, 1, (.line 2)⟩,
    ⟨8, 2, (.ret (.inst 6))⟩] }

/-- `vectors.vDiv` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_21 : Func :=
  { source_21 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 0, (.arg 1)⟩,
    ⟨2, 1, (.line 2)⟩,
    ⟨3, 2, (.cmp .ne (.inst 0) (.agg 0 #[(.int 3 (-2147483648 : Int)), (.int 3 (-2147483648 : Int)), (.int 3 (-2147483648 : Int)), (.int 3 (-2147483648 : Int))]))⟩,
    ⟨4, 2, (.cmp .ne (.inst 1) (.agg 0 #[(.int 3 (-1 : Int)), (.int 3 (-1 : Int)), (.int 3 (-1 : Int)), (.int 3 (-1 : Int))]))⟩,
    ⟨5, 2, (.boolOr (.inst 3) (.inst 4))⟩,
    ⟨6, 4, (.reduce .and (.inst 5))⟩,
    ⟨9, 1, (.block #[⟨10, 5, (.condBr (.inst 6) #[⟨11, 5, (.br 9 .void)⟩] #[⟨7, 5, (.call (.func "debug.FullPanic((function 'defaultPanic')).integerOverflow" true none) #[])⟩,
    ⟨8, 5, .unreach⟩])⟩])⟩,
    ⟨12, 2, (.cmp .ne (.inst 1) (.agg 0 #[(.int 3 (0 : Int)), (.int 3 (0 : Int)), (.int 3 (0 : Int)), (.int 3 (0 : Int))]))⟩,
    ⟨13, 4, (.reduce .and (.inst 12))⟩,
    ⟨16, 1, (.block #[⟨17, 5, (.condBr (.inst 13) #[⟨18, 5, (.br 16 .void)⟩] #[⟨14, 5, (.call (.func "debug.FullPanic((function 'defaultPanic')).divideByZero" true none) #[])⟩,
    ⟨15, 5, .unreach⟩])⟩])⟩,
    ⟨19, 0, (.div .divTrunc (.inst 0) (.inst 1))⟩,
    ⟨20, 1, (.line 2)⟩,
    ⟨21, 5, (.ret (.inst 19))⟩] }

/-- `vectors.vLess` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_22 : Func :=
  { source_22 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 0, (.arg 1)⟩,
    ⟨2, 1, (.line 2)⟩,
    ⟨3, 2, (.cmp .lt (.inst 0) (.inst 1))⟩,
    ⟨4, 0, (.select (.inst 3) (.inst 0) (.inst 1))⟩,
    ⟨5, 1, (.line 2)⟩,
    ⟨6, 3, (.ret (.inst 4))⟩] }

/-- `vectors.vMinMax` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_23 : Func :=
  { source_23 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 0, (.arg 1)⟩,
    ⟨2, 1, (.line 2)⟩,
    ⟨3, 0, (.minMax false (.inst 0) (.inst 1))⟩,
    ⟨4, 0, (.minMax true (.inst 0) (.inst 1))⟩,
    ⟨5, 0, (.arith .add .wrap (.inst 3) (.inst 4))⟩,
    ⟨6, 1, (.line 2)⟩,
    ⟨7, 2, (.ret (.inst 5))⟩] }

/-- `vectors.vMod` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_24 : Func :=
  { source_24 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 0, (.arg 1)⟩,
    ⟨2, 1, (.line 2)⟩,
    ⟨3, 2, (.cmp .ne (.inst 1) (.agg 0 #[(.int 3 (0 : Int)), (.int 3 (0 : Int)), (.int 3 (0 : Int)), (.int 3 (0 : Int))]))⟩,
    ⟨4, 4, (.reduce .and (.inst 3))⟩,
    ⟨7, 1, (.block #[⟨8, 5, (.condBr (.inst 4) #[⟨9, 5, (.br 7 .void)⟩] #[⟨5, 5, (.call (.func "debug.FullPanic((function 'defaultPanic')).divideByZero" true none) #[])⟩,
    ⟨6, 5, .unreach⟩])⟩])⟩,
    ⟨10, 0, (.div .mod (.inst 0) (.inst 1))⟩,
    ⟨11, 1, (.line 2)⟩,
    ⟨12, 5, (.ret (.inst 10))⟩] }

/-- `vectors.vNarrow` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_25 : Func :=
  { source_25 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 2, (.line 2)⟩,
    ⟨2, 1, (.intCast true (.inst 0))⟩,
    ⟨3, 2, (.line 2)⟩,
    ⟨4, 3, (.ret (.inst 2))⟩] }

/-- `vectors.vNeg` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_26 : Func :=
  { source_26 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 1, (.line 2)⟩,
    ⟨2, 0, (.arith .sub .checked (.agg 0 #[(.int 2 (0 : Int)), (.int 2 (0 : Int)), (.int 2 (0 : Int)), (.int 2 (0 : Int))]) (.inst 0))⟩,
    ⟨3, 1, (.line 2)⟩,
    ⟨4, 3, (.ret (.inst 2))⟩] }

/-- `vectors.vOverflow` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_27 : Func :=
  { source_27 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 0, (.arg 1)⟩,
    ⟨2, 1, (.line 2)⟩,
    ⟨3, 2, (.withOverflow .add (.inst 0) (.inst 1))⟩,
    ⟨4, 3, .alloc⟩,
    ⟨5, 1, (.store (.inst 4) (.inst 3))⟩,
    ⟨6, 4, (.bitcast false (.inst 4))⟩,
    ⟨7, 1, (.dbg (some "r") (some (.inst 3)))⟩,
    ⟨8, 1, (.line 3)⟩,
    ⟨9, 5, (.fieldPtr (.inst 6) 0)⟩,
    ⟨10, 0, (.load (.inst 9))⟩,
    ⟨11, 1, (.line 3)⟩,
    ⟨12, 6, (.fieldPtr (.inst 6) 1)⟩,
    ⟨13, 7, (.load (.inst 12))⟩,
    ⟨14, 0, (.intCast false (.inst 13))⟩,
    ⟨15, 0, (.arith .add .wrap (.inst 10) (.inst 14))⟩,
    ⟨16, 1, (.line 3)⟩,
    ⟨17, 8, (.ret (.inst 15))⟩] }

/-- `vectors.vShift` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_28 : Func :=
  { source_28 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 0, (.arg 1)⟩,
    ⟨2, 1, (.line 2)⟩,
    ⟨3, 2, (.trunc (.inst 1))⟩,
    ⟨4, 1, (.dbg (some "k") (some (.inst 3)))⟩,
    ⟨5, 1, (.line 3)⟩,
    ⟨6, 0, (.shift .shl (.inst 0) (.inst 3))⟩,
    ⟨7, 1, (.line 3)⟩,
    ⟨8, 0, (.shift .shr (.inst 0) (.inst 3))⟩,
    ⟨9, 0, (.bit .or (.inst 6) (.inst 8))⟩,
    ⟨10, 1, (.line 3)⟩,
    ⟨11, 3, (.ret (.inst 9))⟩] }

/-- `vectors.vToFloat` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_29 : Func :=
  { source_29 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 2, (.line 2)⟩,
    ⟨2, 1, (.floatFromInt (.inst 0))⟩,
    ⟨3, 2, (.line 2)⟩,
    ⟨4, 3, (.ret (.inst 2))⟩] }

/-- `vectors.xorLanes` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_30 : Func :=
  { source_30 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 2, (.line 2)⟩,
    ⟨2, 1, (.reduce .xor (.inst 0))⟩,
    ⟨3, 2, (.line 2)⟩,
    ⟨4, 3, (.ret (.inst 2))⟩] }

/-- The exported program. -/
def rawProgram : Program := { program with funcs := #[raw_0, raw_1, raw_2, raw_3, raw_4, raw_5, raw_6, raw_7, raw_8, raw_9, raw_10, raw_11, raw_12, raw_13, raw_14, raw_15, raw_16, raw_17, raw_18, raw_19, raw_20, raw_21, raw_22, raw_23, raw_24, raw_25, raw_26, raw_27, raw_28, raw_29, raw_30] }

instance : Models rawProgram := .empty rfl

/-- The two programs differ in the bodies of their functions only. -/
theorem rawShells : program.funcs.toList.map shell = rawProgram.funcs.toList.map shell := rfl

theorem rawAlike : Alike rawProgram program :=
  .of_shells rawShells rfl (.inl rfl)

/-- The steps from `raw_0` to `source_0`. -/
def rawSteps_0 : List Step := [(.rename (.node (.node (.node .nil 0 0 .nil) 1 1 (.node .nil 2 6 .nil)) 3 2 (.node (.node .nil 4 3 .nil) 5 4 (.node .nil 6 5 .nil))) (.node (.node (.node .nil 0 0 .nil) 1 1 (.node .nil 2 3 .nil)) 3 4 (.node (.node .nil 4 5 .nil) 5 6 (.node .nil 6 2 .nil))) 7)]

/-- The steps from `raw_1` to `source_1`. -/
def rawSteps_1 : List Step := [(.rename (.node (.node .nil 0 0 (.node .nil 1 3 .nil)) 2 1 (.node .nil 3 4 (.node .nil 4 2 .nil))) (.node (.node .nil 0 0 (.node .nil 1 2 .nil)) 2 4 (.node .nil 3 1 (.node .nil 4 3 .nil))) 5)]

/-- The steps from `raw_2` to `source_2`. -/
def rawSteps_2 : List Step := [(.rename (.node (.node .nil 0 0 (.node .nil 1 1 .nil)) 2 4 (.node (.node .nil 3 2 .nil) 4 5 (.node .nil 5 3 .nil))) (.node (.node .nil 0 0 (.node .nil 1 1 .nil)) 2 3 (.node (.node .nil 3 5 .nil) 4 2 (.node .nil 5 4 .nil))) 6)]

/-- The steps from `raw_6` to `source_6`. -/
def rawSteps_6 : List Step := [(.rename (.node (.node .nil 0 0 (.node .nil 1 1 .nil)) 2 4 (.node (.node .nil 3 2 .nil) 4 5 (.node .nil 5 3 .nil))) (.node (.node .nil 0 0 (.node .nil 1 1 .nil)) 2 3 (.node (.node .nil 3 5 .nil) 4 2 (.node .nil 5 4 .nil))) 6)]

/-- The steps from `raw_7` to `source_7`. -/
def rawSteps_7 : List Step := [(.rename (.node (.node .nil 0 0 (.node .nil 1 3 .nil)) 2 1 (.node .nil 3 4 (.node .nil 4 2 .nil))) (.node (.node .nil 0 0 (.node .nil 1 2 .nil)) 2 4 (.node .nil 3 1 (.node .nil 4 3 .nil))) 5)]

/-- The steps from `raw_8` to `source_8`. -/
def rawSteps_8 : List Step := [(.rename (.node (.node .nil 0 0 (.node .nil 1 3 .nil)) 2 1 (.node .nil 3 4 (.node .nil 4 2 .nil))) (.node (.node .nil 0 0 (.node .nil 1 2 .nil)) 2 4 (.node .nil 3 1 (.node .nil 4 3 .nil))) 5)]

/-- The steps from `raw_9` to `source_9`. -/
def rawSteps_9 : List Step := [(.rename (.node (.node .nil 0 0 (.node .nil 1 3 .nil)) 2 1 (.node .nil 3 4 (.node .nil 4 2 .nil))) (.node (.node .nil 0 0 (.node .nil 1 2 .nil)) 2 4 (.node .nil 3 1 (.node .nil 4 3 .nil))) 5)]

/-- The steps from `raw_10` to `source_10`. -/
def rawSteps_10 : List Step := [(.rename (.node (.node (.node .nil 0 0 .nil) 1 1 (.node .nil 2 2 .nil)) 3 5 (.node (.node .nil 4 3 .nil) 5 6 (.node .nil 6 4 .nil))) (.node (.node (.node .nil 0 0 .nil) 1 1 (.node .nil 2 2 .nil)) 3 4 (.node (.node .nil 4 6 .nil) 5 3 (.node .nil 6 5 .nil))) 7)]

/-- The steps from `raw_11` to `source_11`. -/
def rawSteps_11 : List Step := [(.rename (.node (.node .nil 0 0 (.node .nil 1 3 .nil)) 2 1 (.node .nil 3 4 (.node .nil 4 2 .nil))) (.node (.node .nil 0 0 (.node .nil 1 2 .nil)) 2 4 (.node .nil 3 1 (.node .nil 4 3 .nil))) 5)]

/-- The steps from `raw_12` to `source_12`. -/
def rawSteps_12 : List Step := [(.rename (.node (.node (.node .nil 0 0 (.node .nil 1 1 .nil)) 2 10 (.node .nil 3 2 (.node .nil 4 6 .nil))) 5 7 (.node (.node .nil 6 3 (.node .nil 7 4 .nil)) 8 5 (.node (.node .nil 9 8 .nil) 10 11 (.node .nil 11 9 .nil)))) (.node (.node (.node .nil 0 0 (.node .nil 1 1 .nil)) 2 3 (.node .nil 3 6 (.node .nil 4 7 .nil))) 5 8 (.node (.node .nil 6 4 (.node .nil 7 5 .nil)) 8 9 (.node (.node .nil 9 11 .nil) 10 2 (.node .nil 11 10 .nil)))) 12)]

/-- The steps from `raw_13` to `source_13`. -/
def rawSteps_13 : List Step := [(.rename (.node (.node (.node .nil 0 0 (.node .nil 1 1 .nil)) 2 10 (.node .nil 3 2 (.node .nil 4 6 .nil))) 5 7 (.node (.node .nil 6 3 (.node .nil 7 4 .nil)) 8 5 (.node (.node .nil 9 8 .nil) 10 11 (.node .nil 11 9 .nil)))) (.node (.node (.node .nil 0 0 (.node .nil 1 1 .nil)) 2 3 (.node .nil 3 6 (.node .nil 4 7 .nil))) 5 8 (.node (.node .nil 6 4 (.node .nil 7 5 .nil)) 8 9 (.node (.node .nil 9 11 .nil) 10 2 (.node .nil 11 10 .nil)))) 12)]

/-- The steps from `raw_14` to `source_14`. -/
def rawSteps_14 : List Step := [(.rename (.node (.node .nil 0 0 (.node .nil 1 1 .nil)) 2 4 (.node (.node .nil 3 2 .nil) 4 5 (.node .nil 5 3 .nil))) (.node (.node .nil 0 0 (.node .nil 1 1 .nil)) 2 3 (.node (.node .nil 3 5 .nil) 4 2 (.node .nil 5 4 .nil))) 6)]

/-- The steps from `raw_15` to `source_15`. -/
def rawSteps_15 : List Step := [(.rename (.node (.node (.node .nil 0 0 .nil) 1 1 (.node .nil 2 5 (.node .nil 3 2 .nil))) 4 6 (.node (.node .nil 5 7 .nil) 6 3 (.node .nil 7 8 (.node .nil 8 4 .nil)))) (.node (.node (.node .nil 0 0 .nil) 1 1 (.node .nil 2 3 (.node .nil 3 6 .nil))) 4 8 (.node (.node .nil 5 2 .nil) 6 4 (.node .nil 7 5 (.node .nil 8 7 .nil)))) 9)]

/-- The steps from `raw_16` to `source_16`. -/
def rawSteps_16 : List Step := [(.rename (.node (.node (.node .nil 0 0 (.node .nil 1 6 .nil)) 2 1 (.node .nil 3 2 (.node .nil 4 7 .nil))) 5 8 (.node (.node .nil 6 3 (.node .nil 7 9 .nil)) 8 4 (.node .nil 9 10 (.node .nil 10 5 .nil)))) (.node (.node (.node .nil 0 0 (.node .nil 1 2 .nil)) 2 3 (.node .nil 3 6 (.node .nil 4 8 .nil))) 5 10 (.node (.node .nil 6 1 (.node .nil 7 4 .nil)) 8 5 (.node .nil 9 7 (.node .nil 10 9 .nil)))) 11)]

/-- The steps from `raw_17` to `source_17`. -/
def rawSteps_17 : List Step := [(.rename (.node (.node (.node .nil 0 0 .nil) 1 1 (.node .nil 2 5 .nil)) 3 2 (.node (.node .nil 4 3 .nil) 5 6 (.node .nil 6 4 .nil))) (.node (.node (.node .nil 0 0 .nil) 1 1 (.node .nil 2 3 .nil)) 3 4 (.node (.node .nil 4 6 .nil) 5 2 (.node .nil 6 5 .nil))) 7)]

/-- The steps from `raw_18` to `source_18`. -/
def rawSteps_18 : List Step := [(.rename (.node (.node .nil 0 0 (.node .nil 1 3 .nil)) 2 1 (.node .nil 3 4 (.node .nil 4 2 .nil))) (.node (.node .nil 0 0 (.node .nil 1 2 .nil)) 2 4 (.node .nil 3 1 (.node .nil 4 3 .nil))) 5)]

/-- The steps from `raw_19` to `source_19`. -/
def rawSteps_19 : List Step := [(.rename (.node (.node .nil 0 0 (.node .nil 1 3 .nil)) 2 1 (.node .nil 3 4 (.node .nil 4 2 .nil))) (.node (.node .nil 0 0 (.node .nil 1 2 .nil)) 2 4 (.node .nil 3 1 (.node .nil 4 3 .nil))) 5)]

/-- The steps from `raw_20` to `source_20`. -/
def rawSteps_20 : List Step := [(.rename (.node (.node (.node .nil 0 0 .nil) 1 1 (.node .nil 2 7 (.node .nil 3 2 .nil))) 4 3 (.node (.node .nil 5 4 .nil) 6 5 (.node .nil 7 8 (.node .nil 8 6 .nil)))) (.node (.node (.node .nil 0 0 .nil) 1 1 (.node .nil 2 3 (.node .nil 3 4 .nil))) 4 5 (.node (.node .nil 5 6 .nil) 6 8 (.node .nil 7 2 (.node .nil 8 7 .nil)))) 9)]

/-- The steps from `raw_22` to `source_22`. -/
def rawSteps_22 : List Step := [(.rename (.node (.node (.node .nil 0 0 .nil) 1 1 (.node .nil 2 5 .nil)) 3 2 (.node (.node .nil 4 3 .nil) 5 6 (.node .nil 6 4 .nil))) (.node (.node (.node .nil 0 0 .nil) 1 1 (.node .nil 2 3 .nil)) 3 4 (.node (.node .nil 4 6 .nil) 5 2 (.node .nil 6 5 .nil))) 7)]

/-- The steps from `raw_23` to `source_23`. -/
def rawSteps_23 : List Step := [(.rename (.node (.node (.node .nil 0 0 .nil) 1 1 (.node .nil 2 6 .nil)) 3 2 (.node (.node .nil 4 3 .nil) 5 4 (.node .nil 6 7 (.node .nil 7 5 .nil)))) (.node (.node (.node .nil 0 0 .nil) 1 1 (.node .nil 2 3 .nil)) 3 4 (.node (.node .nil 4 5 .nil) 5 7 (.node .nil 6 2 (.node .nil 7 6 .nil)))) 8)]

/-- The steps from `raw_25` to `source_25`. -/
def rawSteps_25 : List Step := [(.rename (.node (.node .nil 0 0 (.node .nil 1 3 .nil)) 2 1 (.node .nil 3 4 (.node .nil 4 2 .nil))) (.node (.node .nil 0 0 (.node .nil 1 2 .nil)) 2 4 (.node .nil 3 1 (.node .nil 4 3 .nil))) 5)]

/-- The steps from `raw_28` to `source_28`. -/
def rawSteps_28 : List Step := [(.rename (.node (.node (.node .nil 0 0 (.node .nil 1 1 .nil)) 2 7 (.node .nil 3 2 (.node .nil 4 8 .nil))) 5 9 (.node (.node .nil 6 3 (.node .nil 7 10 .nil)) 8 4 (.node (.node .nil 9 5 .nil) 10 11 (.node .nil 11 6 .nil)))) (.node (.node (.node .nil 0 0 (.node .nil 1 1 .nil)) 2 3 (.node .nil 3 6 (.node .nil 4 8 .nil))) 5 9 (.node (.node .nil 6 11 (.node .nil 7 2 .nil)) 8 4 (.node (.node .nil 9 5 .nil) 10 7 (.node .nil 11 10 .nil)))) 12)]

/-- The steps from `raw_30` to `source_30`. -/
def rawSteps_30 : List Step := [(.rename (.node (.node .nil 0 0 (.node .nil 1 3 .nil)) 2 1 (.node .nil 3 4 (.node .nil 4 2 .nil))) (.node (.node .nil 0 0 (.node .nil 1 2 .nil)) 2 4 (.node .nil 3 1 (.node .nil 4 3 .nil))) 5)]

attribute [local cbv_eval] callee_0

set_option maxHeartbeats 1120000 in
set_option cbv.maxSteps 1900000 in
set_option maxRecDepth 13000 in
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
    Walk.everyBody (callsTo false []) source_6.body.toList = true ∧
    Step.chain .eq rawSteps_6 raw_6 = Step.chain .eq [] source_6 ∧
    Walk.everyBody (callsTo false []) raw_6.body.toList = true ∧
    Walk.everyBody (callsTo false []) source_7.body.toList = true ∧
    Step.chain .eq rawSteps_7 raw_7 = Step.chain .eq [] source_7 ∧
    Walk.everyBody (callsTo false []) raw_7.body.toList = true ∧
    Walk.everyBody (callsTo false []) source_8.body.toList = true ∧
    Step.chain .eq rawSteps_8 raw_8 = Step.chain .eq [] source_8 ∧
    Walk.everyBody (callsTo false []) raw_8.body.toList = true ∧
    Walk.everyBody (callsTo false []) source_9.body.toList = true ∧
    Step.chain .eq rawSteps_9 raw_9 = Step.chain .eq [] source_9 ∧
    Walk.everyBody (callsTo false []) raw_9.body.toList = true ∧
    Walk.everyBody (callsTo false []) source_10.body.toList = true ∧
    Step.chain .eq rawSteps_10 raw_10 = Step.chain .eq [] source_10 ∧
    Walk.everyBody (callsTo false []) raw_10.body.toList = true ∧
    Walk.everyBody (callsTo false []) source_11.body.toList = true ∧
    Step.chain .eq rawSteps_11 raw_11 = Step.chain .eq [] source_11 ∧
    Walk.everyBody (callsTo false []) raw_11.body.toList = true ∧
    Walk.everyBody (callsTo false ["debug.FullPanic((function 'defaultPanic')).divideByZero"]) source_12.body.toList = true ∧
    Step.chain .eq rawSteps_12 raw_12 = Step.chain .eq [] source_12 ∧
    Walk.everyBody (callsTo false ["debug.FullPanic((function 'defaultPanic')).divideByZero"]) raw_12.body.toList = true ∧
    Walk.everyBody (callsTo false ["debug.FullPanic((function 'defaultPanic')).divideByZero"]) source_13.body.toList = true ∧
    Step.chain .eq rawSteps_13 raw_13 = Step.chain .eq [] source_13 ∧
    Walk.everyBody (callsTo false ["debug.FullPanic((function 'defaultPanic')).divideByZero"]) raw_13.body.toList = true ∧
    Walk.everyBody (callsTo false []) source_14.body.toList = true ∧
    Step.chain .eq rawSteps_14 raw_14 = Step.chain .eq [] source_14 ∧
    Walk.everyBody (callsTo false []) raw_14.body.toList = true ∧
    Walk.everyBody (callsTo false []) source_15.body.toList = true ∧
    Step.chain .eq rawSteps_15 raw_15 = Step.chain .eq [] source_15 ∧
    Walk.everyBody (callsTo false []) raw_15.body.toList = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cbv

set_option maxHeartbeats 992000 in
set_option cbv.maxSteps 1580000 in
set_option maxRecDepth 11400 in
/-- The steps from exported functions to the canonical ones, evaluated, and the names that each calls. -/
theorem raw_steps_1 :
    Walk.everyBody (callsTo false ["vectors.addTo"]) source_16.body.toList = true ∧
    Step.chain .eq rawSteps_16 raw_16 = Step.chain .eq [] source_16 ∧
    Walk.everyBody (callsTo false ["vectors.addTo"]) raw_16.body.toList = true ∧
    Walk.everyBody (callsTo false []) source_17.body.toList = true ∧
    Step.chain .eq rawSteps_17 raw_17 = Step.chain .eq [] source_17 ∧
    Walk.everyBody (callsTo false []) raw_17.body.toList = true ∧
    Walk.everyBody (callsTo false []) source_18.body.toList = true ∧
    Step.chain .eq rawSteps_18 raw_18 = Step.chain .eq [] source_18 ∧
    Walk.everyBody (callsTo false []) raw_18.body.toList = true ∧
    Walk.everyBody (callsTo false []) source_19.body.toList = true ∧
    Step.chain .eq rawSteps_19 raw_19 = Step.chain .eq [] source_19 ∧
    Walk.everyBody (callsTo false []) raw_19.body.toList = true ∧
    Walk.everyBody (callsTo false []) source_20.body.toList = true ∧
    Step.chain .eq rawSteps_20 raw_20 = Step.chain .eq [] source_20 ∧
    Walk.everyBody (callsTo false []) raw_20.body.toList = true ∧
    Walk.everyBody (callsTo false []) source_22.body.toList = true ∧
    Step.chain .eq rawSteps_22 raw_22 = Step.chain .eq [] source_22 ∧
    Walk.everyBody (callsTo false []) raw_22.body.toList = true ∧
    Walk.everyBody (callsTo false []) source_23.body.toList = true ∧
    Step.chain .eq rawSteps_23 raw_23 = Step.chain .eq [] source_23 ∧
    Walk.everyBody (callsTo false []) raw_23.body.toList = true ∧
    Walk.everyBody (callsTo false []) source_25.body.toList = true ∧
    Step.chain .eq rawSteps_25 raw_25 = Step.chain .eq [] source_25 ∧
    Walk.everyBody (callsTo false []) raw_25.body.toList = true ∧
    Walk.everyBody (callsTo false []) source_28.body.toList = true ∧
    Step.chain .eq rawSteps_28 raw_28 = Step.chain .eq [] source_28 ∧
    Walk.everyBody (callsTo false []) raw_28.body.toList = true ∧
    Walk.everyBody (callsTo false []) source_30.body.toList = true ∧
    Step.chain .eq rawSteps_30 raw_30 = Step.chain .eq [] source_30 ∧
    Walk.everyBody (callsTo false []) raw_30.body.toList = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cbv

theorem raw_bound_0 : Bound .eq raw_0 source_0 :=
  Step.bound_of_chain _ _ raw_steps_0.2.1 rfl

theorem raw_bound_1 : Bound .eq raw_1 source_1 :=
  Step.bound_of_chain _ _ raw_steps_0.2.2.2.2.1 rfl

theorem raw_bound_2 : Bound .eq raw_2 source_2 :=
  Step.bound_of_chain _ _ raw_steps_0.2.2.2.2.2.2.2.1 rfl

theorem raw_bound_6 : Bound .eq raw_6 source_6 :=
  Step.bound_of_chain _ _ raw_steps_0.2.2.2.2.2.2.2.2.2.2.1 rfl

theorem raw_bound_7 : Bound .eq raw_7 source_7 :=
  Step.bound_of_chain _ _ raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl

theorem raw_bound_8 : Bound .eq raw_8 source_8 :=
  Step.bound_of_chain _ _ raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl

theorem raw_bound_9 : Bound .eq raw_9 source_9 :=
  Step.bound_of_chain _ _ raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl

theorem raw_bound_10 : Bound .eq raw_10 source_10 :=
  Step.bound_of_chain _ _ raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl

theorem raw_bound_11 : Bound .eq raw_11 source_11 :=
  Step.bound_of_chain _ _ raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl

theorem raw_bound_12 : Bound .eq raw_12 source_12 :=
  Step.bound_of_chain _ _ raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl

theorem raw_bound_13 : Bound .eq raw_13 source_13 :=
  Step.bound_of_chain _ _ raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl

theorem raw_bound_14 : Bound .eq raw_14 source_14 :=
  Step.bound_of_chain _ _ raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl

theorem raw_bound_15 : Bound .eq raw_15 source_15 :=
  Step.bound_of_chain _ _ raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl

theorem raw_bound_16 : Bound .eq raw_16 source_16 :=
  Step.bound_of_chain _ _ raw_steps_1.2.1 rfl

theorem raw_bound_17 : Bound .eq raw_17 source_17 :=
  Step.bound_of_chain _ _ raw_steps_1.2.2.2.2.1 rfl

theorem raw_bound_18 : Bound .eq raw_18 source_18 :=
  Step.bound_of_chain _ _ raw_steps_1.2.2.2.2.2.2.2.1 rfl

theorem raw_bound_19 : Bound .eq raw_19 source_19 :=
  Step.bound_of_chain _ _ raw_steps_1.2.2.2.2.2.2.2.2.2.2.1 rfl

theorem raw_bound_20 : Bound .eq raw_20 source_20 :=
  Step.bound_of_chain _ _ raw_steps_1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl

theorem raw_bound_22 : Bound .eq raw_22 source_22 :=
  Step.bound_of_chain _ _ raw_steps_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl

theorem raw_bound_23 : Bound .eq raw_23 source_23 :=
  Step.bound_of_chain _ _ raw_steps_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl

theorem raw_bound_25 : Bound .eq raw_25 source_25 :=
  Step.bound_of_chain _ _ raw_steps_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl

theorem raw_bound_28 : Bound .eq raw_28 source_28 :=
  Step.bound_of_chain _ _ raw_steps_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl

theorem raw_bound_30 : Bound .eq raw_30 source_30 :=
  Step.bound_of_chain _ _ raw_steps_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl

theorem rawRefs : _root_.Air2Lean.Eval.refs program.funcs = _root_.Air2Lean.Eval.refs rawProgram.funcs :=
  refs_of_shells rawShells

-- The exported program's step policy.
theorem rawPolicies_row_0 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_0
    ⟨10, true, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_1 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_1
    ⟨24, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_2 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_2
    ⟨28, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_3 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_3
    ⟨7, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_4 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_4
    ⟨9, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_5 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_5
    ⟨5, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_6 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_6
    ⟨29, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_7 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_7
    ⟨16, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_8 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_8
    ⟨15, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_9 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_9
    ⟨18, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_10 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_10
    ⟨3, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_11 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_11
    ⟨17, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_12 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_12
    ⟨0, false, false, false, false, [], [], [31]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_13 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_13
    ⟨4, false, false, false, false, [], [], [31]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_14 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_14
    ⟨13, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_15 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_15
    ⟨21, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_16 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_16
    ⟨30, true, false, false, false, [10], [], [10]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_17 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_17
    ⟨23, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_18 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_18
    ⟨22, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_19 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_19
    ⟨6, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_20 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_20
    ⟨12, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_21 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_21
    ⟨8, false, false, false, false, [], [], [32, 31]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_22 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_22
    ⟨11, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_23 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_23
    ⟨20, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_24 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_24
    ⟨1, false, false, false, false, [], [], [31]⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_25 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_25
    ⟨19, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_26 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_26
    ⟨2, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_27 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_27
    ⟨27, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_28 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_28
    ⟨14, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_29 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_29
    ⟨26, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_30 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_30
    ⟨25, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_all : _root_.Air2Lean.Eval.Rows policies_codes (_root_.Air2Lean.Eval.refs program.funcs) rawProgram.funcs.toList policies_rows :=
  ⟨rawPolicies_row_0, rawPolicies_row_1, rawPolicies_row_2, rawPolicies_row_3, rawPolicies_row_4, rawPolicies_row_5, rawPolicies_row_6, rawPolicies_row_7, rawPolicies_row_8, rawPolicies_row_9, rawPolicies_row_10, rawPolicies_row_11, rawPolicies_row_12, rawPolicies_row_13, rawPolicies_row_14, rawPolicies_row_15, rawPolicies_row_16, rawPolicies_row_17, rawPolicies_row_18, rawPolicies_row_19, rawPolicies_row_20, rawPolicies_row_21, rawPolicies_row_22, rawPolicies_row_23, rawPolicies_row_24, rawPolicies_row_25, rawPolicies_row_26, rawPolicies_row_27, rawPolicies_row_28, rawPolicies_row_29, rawPolicies_row_30, trivial⟩

set_option maxHeartbeats 400000 in
theorem rawPolicies : rawProgram.tickPolicies =
    #[("vectors.addTo", { loop := true, entry := false, frame := false }),
      ("vectors.andLanes", { loop := false, entry := false, frame := false }),
      ("vectors.checkedAdd", { loop := false, entry := false, frame := false }),
      ("vectors.fDot", { loop := false, entry := false, frame := false }),
      ("vectors.fMax", { loop := false, entry := false, frame := false }),
      ("vectors.fMin", { loop := false, entry := false, frame := false }),
      ("vectors.interleave", { loop := false, entry := false, frame := false }),
      ("vectors.maxLane", { loop := false, entry := false, frame := false }),
      ("vectors.minLane", { loop := false, entry := false, frame := false }),
      ("vectors.orLanes", { loop := false, entry := false, frame := false }),
      ("vectors.pick", { loop := false, entry := false, frame := false }),
      ("vectors.reverse", { loop := false, entry := false, frame := false }),
      ("vectors.sMod", { loop := false, entry := false, frame := false }),
      ("vectors.sRem", { loop := false, entry := false, frame := false }),
      ("vectors.satAdd", { loop := false, entry := false, frame := false }),
      ("vectors.splatAdd", { loop := false, entry := false, frame := false }),
      ("vectors.twiceInMem", { loop := true, entry := false, frame := false }),
      ("vectors.uDotWrap", { loop := false, entry := false, frame := false }),
      ("vectors.uMinLane", { loop := false, entry := false, frame := false }),
      ("vectors.vAbs", { loop := false, entry := false, frame := false }),
      ("vectors.vBits", { loop := false, entry := false, frame := false }),
      ("vectors.vDiv", { loop := false, entry := false, frame := false }),
      ("vectors.vLess", { loop := false, entry := false, frame := false }),
      ("vectors.vMinMax", { loop := false, entry := false, frame := false }),
      ("vectors.vMod", { loop := false, entry := false, frame := false }),
      ("vectors.vNarrow", { loop := false, entry := false, frame := false }),
      ("vectors.vNeg", { loop := false, entry := false, frame := false }),
      ("vectors.vOverflow", { loop := false, entry := false, frame := false }),
      ("vectors.vShift", { loop := false, entry := false, frame := false }),
      ("vectors.vToFloat", { loop := false, entry := false, frame := false }),
      ("vectors.xorLanes", { loop := false, entry := false, frame := false })] :=
  _root_.Air2Lean.Eval.tickPolicies_of policies_order rawRefs rawPolicies_all
    (by decide +kernel) (by decide +kernel) rfl policies_table

theorem rawFuncs_names : (rawProgram.funcs.toList.map (·.name)).Nodup := names_of_shells rawShells policies_names

theorem rawLookup_0 : rawProgram.lookup "vectors.addTo" = some raw_0 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 0 rfl rfl
theorem rawTick_0 : rawProgram.tickPolicy "vectors.addTo" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 0 rfl
theorem rawLookup_1 : rawProgram.lookup "vectors.andLanes" = some raw_1 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 1 rfl rfl
theorem rawTick_1 : rawProgram.tickPolicy "vectors.andLanes" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 1 rfl
theorem rawLookup_2 : rawProgram.lookup "vectors.checkedAdd" = some raw_2 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 2 rfl rfl
theorem rawTick_2 : rawProgram.tickPolicy "vectors.checkedAdd" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 2 rfl
theorem rawLookup_6 : rawProgram.lookup "vectors.interleave" = some raw_6 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 6 rfl rfl
theorem rawTick_6 : rawProgram.tickPolicy "vectors.interleave" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 6 rfl
theorem rawLookup_7 : rawProgram.lookup "vectors.maxLane" = some raw_7 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 7 rfl rfl
theorem rawTick_7 : rawProgram.tickPolicy "vectors.maxLane" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 7 rfl
theorem rawLookup_8 : rawProgram.lookup "vectors.minLane" = some raw_8 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 8 rfl rfl
theorem rawTick_8 : rawProgram.tickPolicy "vectors.minLane" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 8 rfl
theorem rawLookup_9 : rawProgram.lookup "vectors.orLanes" = some raw_9 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 9 rfl rfl
theorem rawTick_9 : rawProgram.tickPolicy "vectors.orLanes" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 9 rfl
theorem rawLookup_10 : rawProgram.lookup "vectors.pick" = some raw_10 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 10 rfl rfl
theorem rawTick_10 : rawProgram.tickPolicy "vectors.pick" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 10 rfl
theorem rawLookup_11 : rawProgram.lookup "vectors.reverse" = some raw_11 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 11 rfl rfl
theorem rawTick_11 : rawProgram.tickPolicy "vectors.reverse" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 11 rfl
theorem rawLookup_12 : rawProgram.lookup "vectors.sMod" = some raw_12 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 12 rfl rfl
theorem rawTick_12 : rawProgram.tickPolicy "vectors.sMod" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 12 rfl
theorem rawLookup_13 : rawProgram.lookup "vectors.sRem" = some raw_13 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 13 rfl rfl
theorem rawTick_13 : rawProgram.tickPolicy "vectors.sRem" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 13 rfl
theorem rawLookup_14 : rawProgram.lookup "vectors.satAdd" = some raw_14 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 14 rfl rfl
theorem rawTick_14 : rawProgram.tickPolicy "vectors.satAdd" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 14 rfl
theorem rawLookup_15 : rawProgram.lookup "vectors.splatAdd" = some raw_15 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 15 rfl rfl
theorem rawTick_15 : rawProgram.tickPolicy "vectors.splatAdd" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 15 rfl
theorem rawLookup_16 : rawProgram.lookup "vectors.twiceInMem" = some raw_16 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 16 rfl rfl
theorem rawTick_16 : rawProgram.tickPolicy "vectors.twiceInMem" = ⟨true, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 16 rfl
theorem rawLookup_17 : rawProgram.lookup "vectors.uDotWrap" = some raw_17 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 17 rfl rfl
theorem rawTick_17 : rawProgram.tickPolicy "vectors.uDotWrap" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 17 rfl
theorem rawLookup_18 : rawProgram.lookup "vectors.uMinLane" = some raw_18 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 18 rfl rfl
theorem rawTick_18 : rawProgram.tickPolicy "vectors.uMinLane" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 18 rfl
theorem rawLookup_19 : rawProgram.lookup "vectors.vAbs" = some raw_19 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 19 rfl rfl
theorem rawTick_19 : rawProgram.tickPolicy "vectors.vAbs" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 19 rfl
theorem rawLookup_20 : rawProgram.lookup "vectors.vBits" = some raw_20 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 20 rfl rfl
theorem rawTick_20 : rawProgram.tickPolicy "vectors.vBits" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 20 rfl
theorem rawLookup_22 : rawProgram.lookup "vectors.vLess" = some raw_22 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 22 rfl rfl
theorem rawTick_22 : rawProgram.tickPolicy "vectors.vLess" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 22 rfl
theorem rawLookup_23 : rawProgram.lookup "vectors.vMinMax" = some raw_23 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 23 rfl rfl
theorem rawTick_23 : rawProgram.tickPolicy "vectors.vMinMax" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 23 rfl
theorem rawLookup_25 : rawProgram.lookup "vectors.vNarrow" = some raw_25 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 25 rfl rfl
theorem rawTick_25 : rawProgram.tickPolicy "vectors.vNarrow" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 25 rfl
theorem rawLookup_28 : rawProgram.lookup "vectors.vShift" = some raw_28 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 28 rfl rfl
theorem rawTick_28 : rawProgram.tickPolicy "vectors.vShift" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 28 rfl
theorem rawLookup_30 : rawProgram.lookup "vectors.xorLanes" = some raw_30 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 30 rfl rfl
theorem rawTick_30 : rawProgram.tickPolicy "vectors.xorLanes" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 30 rfl

def rawNames_eq : Table := ["vectors.addTo", "vectors.andLanes", "vectors.checkedAdd", "vectors.interleave", "vectors.maxLane", "vectors.minLane", "vectors.orLanes", "vectors.pick", "vectors.reverse", "vectors.sMod", "vectors.sRem", "vectors.satAdd", "vectors.splatAdd", "vectors.twiceInMem", "vectors.uDotWrap", "vectors.uMinLane", "vectors.vAbs", "vectors.vBits", "vectors.vLess", "vectors.vMinMax", "vectors.vNarrow", "vectors.vShift", "vectors.xorLanes"]

def rawCalled_eq : Table := rawNames_eq

theorem raw_run_eq {n : String} (hn : n ∈ rawNames_eq) (args : List Value) :
    (run rawProgram n args) = (run program n args) :=
  have h : Linked .eq rawProgram program rawNames_eq := ⟨⟨raw_0, source_0, rawLookup_0, lookup_addTo, raw_bound_0.mono (by decide)⟩, ⟨⟨raw_1, source_1, rawLookup_1, lookup_andLanes, raw_bound_1.mono (by decide)⟩, ⟨⟨raw_2, source_2, rawLookup_2, lookup_checkedAdd, raw_bound_2.mono (by decide)⟩, ⟨⟨raw_6, source_6, rawLookup_6, lookup_interleave, raw_bound_6.mono (by decide)⟩, ⟨⟨raw_7, source_7, rawLookup_7, lookup_maxLane, raw_bound_7.mono (by decide)⟩, ⟨⟨raw_8, source_8, rawLookup_8, lookup_minLane, raw_bound_8.mono (by decide)⟩, ⟨⟨raw_9, source_9, rawLookup_9, lookup_orLanes, raw_bound_9.mono (by decide)⟩, ⟨⟨raw_10, source_10, rawLookup_10, lookup_pick, raw_bound_10.mono (by decide)⟩, ⟨⟨raw_11, source_11, rawLookup_11, lookup_reverse, raw_bound_11.mono (by decide)⟩, ⟨⟨raw_12, source_12, rawLookup_12, lookup_sMod, raw_bound_12.mono (by decide)⟩, ⟨⟨raw_13, source_13, rawLookup_13, lookup_sRem, raw_bound_13.mono (by decide)⟩, ⟨⟨raw_14, source_14, rawLookup_14, lookup_satAdd, raw_bound_14.mono (by decide)⟩, ⟨⟨raw_15, source_15, rawLookup_15, lookup_splatAdd, raw_bound_15.mono (by decide)⟩, ⟨⟨raw_16, source_16, rawLookup_16, lookup_twiceInMem, raw_bound_16.mono (by decide)⟩, ⟨⟨raw_17, source_17, rawLookup_17, lookup_uDotWrap, raw_bound_17.mono (by decide)⟩, ⟨⟨raw_18, source_18, rawLookup_18, lookup_uMinLane, raw_bound_18.mono (by decide)⟩, ⟨⟨raw_19, source_19, rawLookup_19, lookup_vAbs, raw_bound_19.mono (by decide)⟩, ⟨⟨raw_20, source_20, rawLookup_20, lookup_vBits, raw_bound_20.mono (by decide)⟩, ⟨⟨raw_22, source_22, rawLookup_22, lookup_vLess, raw_bound_22.mono (by decide)⟩, ⟨⟨raw_23, source_23, rawLookup_23, lookup_vMinMax, raw_bound_23.mono (by decide)⟩, ⟨⟨raw_25, source_25, rawLookup_25, lookup_vNarrow, raw_bound_25.mono (by decide)⟩, ⟨⟨raw_28, source_28, rawLookup_28, lookup_vShift, raw_bound_28.mono (by decide)⟩, ⟨⟨raw_30, source_30, rawLookup_30, lookup_xorLanes, raw_bound_30.mono (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  run_linked (r := .eq) (called := rawCalled_eq) h rawAlike (samePolicy_of ⟨rawTick_0.trans tick_addTo.symm, ⟨rawTick_1.trans tick_andLanes.symm, ⟨rawTick_2.trans tick_checkedAdd.symm, ⟨rawTick_6.trans tick_interleave.symm, ⟨rawTick_7.trans tick_maxLane.symm, ⟨rawTick_8.trans tick_minLane.symm, ⟨rawTick_9.trans tick_orLanes.symm, ⟨rawTick_10.trans tick_pick.symm, ⟨rawTick_11.trans tick_reverse.symm, ⟨rawTick_12.trans tick_sMod.symm, ⟨rawTick_13.trans tick_sRem.symm, ⟨rawTick_14.trans tick_satAdd.symm, ⟨rawTick_15.trans tick_splatAdd.symm, ⟨rawTick_16.trans tick_twiceInMem.symm, ⟨rawTick_17.trans tick_uDotWrap.symm, ⟨rawTick_18.trans tick_uMinLane.symm, ⟨rawTick_19.trans tick_vAbs.symm, ⟨rawTick_20.trans tick_vBits.symm, ⟨rawTick_22.trans tick_vLess.symm, ⟨rawTick_23.trans tick_vMinMax.symm, ⟨rawTick_25.trans tick_vNarrow.symm, ⟨rawTick_28.trans tick_vShift.symm, ⟨rawTick_30.trans tick_xorLanes.symm, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
    (closed_of_calls ⟨⟨raw_0, false, _, rawLookup_0, raw_steps_0.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_1, false, _, rawLookup_1, raw_steps_0.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_2, false, _, rawLookup_2, raw_steps_0.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_6, false, _, rawLookup_6, raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_7, false, _, rawLookup_7, raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_8, false, _, rawLookup_8, raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_9, false, _, rawLookup_9, raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_10, false, _, rawLookup_10, raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_11, false, _, rawLookup_11, raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_12, false, _, rawLookup_12, raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_13, false, _, rawLookup_13, raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_14, false, _, rawLookup_14, raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_15, false, _, rawLookup_15, raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, .inl rfl, by decide +kernel⟩, ⟨⟨raw_16, false, _, rawLookup_16, raw_steps_1.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_17, false, _, rawLookup_17, raw_steps_1.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_18, false, _, rawLookup_18, raw_steps_1.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_19, false, _, rawLookup_19, raw_steps_1.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_20, false, _, rawLookup_20, raw_steps_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_22, false, _, rawLookup_22, raw_steps_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_23, false, _, rawLookup_23, raw_steps_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_25, false, _, rawLookup_25, raw_steps_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_28, false, _, rawLookup_28, raw_steps_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_30, false, _, rawLookup_30, raw_steps_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, .inl rfl, by decide +kernel⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
    (closed_of_calls ⟨⟨source_0, false, _, lookup_addTo, raw_steps_0.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_1, false, _, lookup_andLanes, raw_steps_0.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_2, false, _, lookup_checkedAdd, raw_steps_0.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_6, false, _, lookup_interleave, raw_steps_0.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_7, false, _, lookup_maxLane, raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_8, false, _, lookup_minLane, raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_9, false, _, lookup_orLanes, raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_10, false, _, lookup_pick, raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_11, false, _, lookup_reverse, raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_12, false, _, lookup_sMod, raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_13, false, _, lookup_sRem, raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_14, false, _, lookup_satAdd, raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_15, false, _, lookup_splatAdd, raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_16, false, _, lookup_twiceInMem, raw_steps_1.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_17, false, _, lookup_uDotWrap, raw_steps_1.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_18, false, _, lookup_uMinLane, raw_steps_1.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_19, false, _, lookup_vAbs, raw_steps_1.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_20, false, _, lookup_vBits, raw_steps_1.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_22, false, _, lookup_vLess, raw_steps_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_23, false, _, lookup_vMinMax, raw_steps_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_25, false, _, lookup_vNarrow, raw_steps_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_28, false, _, lookup_vShift, raw_steps_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_30, false, _, lookup_xorLanes, raw_steps_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
    (fun _ h => .inl h) hn args

theorem rawClosedTable : Closed program table (table ++ []) = true :=
  closed_of_calls ⟨⟨source_0, false, _, lookup_addTo, raw_steps_0.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_1, false, _, lookup_andLanes, raw_steps_0.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_2, false, _, lookup_checkedAdd, raw_steps_0.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_6, false, _, lookup_interleave, raw_steps_0.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_7, false, _, lookup_maxLane, raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_8, false, _, lookup_minLane, raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_9, false, _, lookup_orLanes, raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_10, false, _, lookup_pick, raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_11, false, _, lookup_reverse, raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_12, false, _, lookup_sMod, raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_13, false, _, lookup_sRem, raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_14, false, _, lookup_satAdd, raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_15, false, _, lookup_splatAdd, raw_steps_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_17, false, _, lookup_uDotWrap, raw_steps_1.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_18, false, _, lookup_uMinLane, raw_steps_1.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_19, false, _, lookup_vAbs, raw_steps_1.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_20, false, _, lookup_vBits, raw_steps_1.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_22, false, _, lookup_vLess, raw_steps_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_23, false, _, lookup_vMinMax, raw_steps_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_25, false, _, lookup_vNarrow, raw_steps_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_28, false, _, lookup_vShift, raw_steps_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_30, false, _, lookup_xorLanes, raw_steps_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- `vectors.addTo`, as exported. -/
theorem addTo_raw (p0 : Zig.Ptr) (p1 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (run rawProgram "vectors.addTo" [(Value.ptr p0), (Value.ofVec (Value.int false 32) p1)]).run m =
      (fun r => (Value.void, r.2)) <$> (Vectors.addTo p0 p1).run m := by
  have h : (run program "vectors.addTo" [(Value.ptr p0), (Value.ofVec (Value.int false 32) p1)]).run m =
      (fun r => (Value.void, r.2)) <$> (Vectors.addTo p0 p1).run m := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact addTo_run p0 p1 m
  rw [raw_run_eq (n := "vectors.addTo") (by decide) [(Value.ptr p0), (Value.ofVec (Value.int false 32) p1)]]
  exact h

/-- `vectors.andLanes`, as exported. -/
theorem andLanes_raw (p0 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (run rawProgram "vectors.andLanes" [(Value.ofVec (Value.int false 32) p0)]).run m =
      (fun v => ((Value.int false 32 v), m)) <$> Vectors.andLanes p0 := by
  have h : (run program "vectors.andLanes" [(Value.ofVec (Value.int false 32) p0)]).run m =
      (fun v => ((Value.int false 32 v), m)) <$> Vectors.andLanes p0 := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact andLanes_run p0 m
  rw [raw_run_eq (n := "vectors.andLanes") (by decide) [(Value.ofVec (Value.int false 32) p0)]]
  exact h

/-- `vectors.checkedAdd`, as exported. -/
theorem checkedAdd_raw (p0 : Zig.Vec (BitVec 32) 4) (p1 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (run rawProgram "vectors.checkedAdd" [(Value.ofVec (Value.int false 32) p0), (Value.ofVec (Value.int false 32) p1)]).run m =
      (fun v => ((Value.ofVec (Value.int false 32) v), m)) <$> Vectors.checkedAdd p0 p1 := by
  have h : (run program "vectors.checkedAdd" [(Value.ofVec (Value.int false 32) p0), (Value.ofVec (Value.int false 32) p1)]).run m =
      (fun v => ((Value.ofVec (Value.int false 32) v), m)) <$> Vectors.checkedAdd p0 p1 := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact checkedAdd_run p0 p1 m
  rw [raw_run_eq (n := "vectors.checkedAdd") (by decide) [(Value.ofVec (Value.int false 32) p0), (Value.ofVec (Value.int false 32) p1)]]
  exact h

/-- `vectors.interleave`, as exported. -/
theorem interleave_raw (p0 : Zig.Vec (BitVec 32) 4) (p1 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (run rawProgram "vectors.interleave" [(Value.ofVec (Value.int false 32) p0), (Value.ofVec (Value.int false 32) p1)]).run m =
      (fun v => ((Value.ofVec (Value.int false 32) v), m)) <$> Vectors.interleave p0 p1 := by
  have h : (run program "vectors.interleave" [(Value.ofVec (Value.int false 32) p0), (Value.ofVec (Value.int false 32) p1)]).run m =
      (fun v => ((Value.ofVec (Value.int false 32) v), m)) <$> Vectors.interleave p0 p1 := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact interleave_run p0 p1 m
  rw [raw_run_eq (n := "vectors.interleave") (by decide) [(Value.ofVec (Value.int false 32) p0), (Value.ofVec (Value.int false 32) p1)]]
  exact h

/-- `vectors.maxLane`, as exported. -/
theorem maxLane_raw (p0 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (run rawProgram "vectors.maxLane" [(Value.ofVec (Value.int true 32) p0)]).run m =
      (fun v => ((Value.int true 32 v), m)) <$> Vectors.maxLane p0 := by
  have h : (run program "vectors.maxLane" [(Value.ofVec (Value.int true 32) p0)]).run m =
      (fun v => ((Value.int true 32 v), m)) <$> Vectors.maxLane p0 := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact maxLane_run p0 m
  rw [raw_run_eq (n := "vectors.maxLane") (by decide) [(Value.ofVec (Value.int true 32) p0)]]
  exact h

/-- `vectors.minLane`, as exported. -/
theorem minLane_raw (p0 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (run rawProgram "vectors.minLane" [(Value.ofVec (Value.int true 32) p0)]).run m =
      (fun v => ((Value.int true 32 v), m)) <$> Vectors.minLane p0 := by
  have h : (run program "vectors.minLane" [(Value.ofVec (Value.int true 32) p0)]).run m =
      (fun v => ((Value.int true 32 v), m)) <$> Vectors.minLane p0 := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact minLane_run p0 m
  rw [raw_run_eq (n := "vectors.minLane") (by decide) [(Value.ofVec (Value.int true 32) p0)]]
  exact h

/-- `vectors.orLanes`, as exported. -/
theorem orLanes_raw (p0 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (run rawProgram "vectors.orLanes" [(Value.ofVec (Value.int false 32) p0)]).run m =
      (fun v => ((Value.int false 32 v), m)) <$> Vectors.orLanes p0 := by
  have h : (run program "vectors.orLanes" [(Value.ofVec (Value.int false 32) p0)]).run m =
      (fun v => ((Value.int false 32 v), m)) <$> Vectors.orLanes p0 := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact orLanes_run p0 m
  rw [raw_run_eq (n := "vectors.orLanes") (by decide) [(Value.ofVec (Value.int false 32) p0)]]
  exact h

/-- `vectors.pick`, as exported. -/
theorem pick_raw (p0 : Zig.Vec (Bool) 4) (p1 : Zig.Vec (BitVec 32) 4) (p2 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (run rawProgram "vectors.pick" [(Value.ofVec Value.bool p0), (Value.ofVec (Value.int false 32) p1), (Value.ofVec (Value.int false 32) p2)]).run m =
      (fun v => ((Value.ofVec (Value.int false 32) v), m)) <$> Vectors.pick p0 p1 p2 := by
  have h : (run program "vectors.pick" [(Value.ofVec Value.bool p0), (Value.ofVec (Value.int false 32) p1), (Value.ofVec (Value.int false 32) p2)]).run m =
      (fun v => ((Value.ofVec (Value.int false 32) v), m)) <$> Vectors.pick p0 p1 p2 := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact pick_run p0 p1 p2 m
  rw [raw_run_eq (n := "vectors.pick") (by decide) [(Value.ofVec Value.bool p0), (Value.ofVec (Value.int false 32) p1), (Value.ofVec (Value.int false 32) p2)]]
  exact h

/-- `vectors.reverse`, as exported. -/
theorem reverse_raw (p0 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (run rawProgram "vectors.reverse" [(Value.ofVec (Value.int false 32) p0)]).run m =
      (fun v => ((Value.ofVec (Value.int false 32) v), m)) <$> Vectors.reverse p0 := by
  have h : (run program "vectors.reverse" [(Value.ofVec (Value.int false 32) p0)]).run m =
      (fun v => ((Value.ofVec (Value.int false 32) v), m)) <$> Vectors.reverse p0 := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact reverse_run p0 m
  rw [raw_run_eq (n := "vectors.reverse") (by decide) [(Value.ofVec (Value.int false 32) p0)]]
  exact h

/-- `vectors.sMod`, as exported. -/
theorem sMod_raw (p0 : BitVec 32) (p1 : BitVec 32) (m : Zig.Mem) :
    (run rawProgram "vectors.sMod" [(Value.int true 32 p0), (Value.int true 32 p1)]).run m =
      (fun v => ((Value.int true 32 v), m)) <$> Vectors.sMod p0 p1 := by
  have h : (run program "vectors.sMod" [(Value.int true 32 p0), (Value.int true 32 p1)]).run m =
      (fun v => ((Value.int true 32 v), m)) <$> Vectors.sMod p0 p1 := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact sMod_run p0 p1 m
  rw [raw_run_eq (n := "vectors.sMod") (by decide) [(Value.int true 32 p0), (Value.int true 32 p1)]]
  exact h

/-- `vectors.sRem`, as exported. -/
theorem sRem_raw (p0 : BitVec 32) (p1 : BitVec 32) (m : Zig.Mem) :
    (run rawProgram "vectors.sRem" [(Value.int true 32 p0), (Value.int true 32 p1)]).run m =
      (fun v => ((Value.int true 32 v), m)) <$> Vectors.sRem p0 p1 := by
  have h : (run program "vectors.sRem" [(Value.int true 32 p0), (Value.int true 32 p1)]).run m =
      (fun v => ((Value.int true 32 v), m)) <$> Vectors.sRem p0 p1 := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact sRem_run p0 p1 m
  rw [raw_run_eq (n := "vectors.sRem") (by decide) [(Value.int true 32 p0), (Value.int true 32 p1)]]
  exact h

/-- `vectors.satAdd`, as exported. -/
theorem satAdd_raw (p0 : Zig.Vec (BitVec 32) 4) (p1 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (run rawProgram "vectors.satAdd" [(Value.ofVec (Value.int false 32) p0), (Value.ofVec (Value.int false 32) p1)]).run m =
      (fun v => ((Value.ofVec (Value.int false 32) v), m)) <$> Vectors.satAdd p0 p1 := by
  have h : (run program "vectors.satAdd" [(Value.ofVec (Value.int false 32) p0), (Value.ofVec (Value.int false 32) p1)]).run m =
      (fun v => ((Value.ofVec (Value.int false 32) v), m)) <$> Vectors.satAdd p0 p1 := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact satAdd_run p0 p1 m
  rw [raw_run_eq (n := "vectors.satAdd") (by decide) [(Value.ofVec (Value.int false 32) p0), (Value.ofVec (Value.int false 32) p1)]]
  exact h

/-- `vectors.splatAdd`, as exported. -/
theorem splatAdd_raw (p0 : Zig.Vec (BitVec 32) 4) (p1 : BitVec 32) (m : Zig.Mem) :
    (run rawProgram "vectors.splatAdd" [(Value.ofVec (Value.int false 32) p0), (Value.int false 32 p1)]).run m =
      (fun v => ((Value.ofVec (Value.int false 32) v), m)) <$> Vectors.splatAdd p0 p1 := by
  have h : (run program "vectors.splatAdd" [(Value.ofVec (Value.int false 32) p0), (Value.int false 32 p1)]).run m =
      (fun v => ((Value.ofVec (Value.int false 32) v), m)) <$> Vectors.splatAdd p0 p1 := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact splatAdd_run p0 p1 m
  rw [raw_run_eq (n := "vectors.splatAdd") (by decide) [(Value.ofVec (Value.int false 32) p0), (Value.int false 32 p1)]]
  exact h

/-- `vectors.twiceInMem`, as exported. -/
theorem twiceInMem_raw (p0 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (run rawProgram "vectors.twiceInMem" [(Value.ofVec (Value.int false 32) p0)]).run m =
      (fun r => ((Value.ofVec (Value.int false 32) r.1), r.2)) <$> (Vectors.twiceInMem p0).run m := by
  have h : (run program "vectors.twiceInMem" [(Value.ofVec (Value.int false 32) p0)]).run m =
      (fun r => ((Value.ofVec (Value.int false 32) r.1), r.2)) <$> (Vectors.twiceInMem p0).run m := by
    exact twiceInMem_run p0 m
  rw [raw_run_eq (n := "vectors.twiceInMem") (by decide) [(Value.ofVec (Value.int false 32) p0)]]
  exact h

/-- `vectors.uDotWrap`, as exported. -/
theorem uDotWrap_raw (p0 : Zig.Vec (BitVec 32) 4) (p1 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (run rawProgram "vectors.uDotWrap" [(Value.ofVec (Value.int false 32) p0), (Value.ofVec (Value.int false 32) p1)]).run m =
      (fun v => ((Value.int false 32 v), m)) <$> Vectors.uDotWrap p0 p1 := by
  have h : (run program "vectors.uDotWrap" [(Value.ofVec (Value.int false 32) p0), (Value.ofVec (Value.int false 32) p1)]).run m =
      (fun v => ((Value.int false 32 v), m)) <$> Vectors.uDotWrap p0 p1 := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact uDotWrap_run p0 p1 m
  rw [raw_run_eq (n := "vectors.uDotWrap") (by decide) [(Value.ofVec (Value.int false 32) p0), (Value.ofVec (Value.int false 32) p1)]]
  exact h

/-- `vectors.uMinLane`, as exported. -/
theorem uMinLane_raw (p0 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (run rawProgram "vectors.uMinLane" [(Value.ofVec (Value.int false 32) p0)]).run m =
      (fun v => ((Value.int false 32 v), m)) <$> Vectors.uMinLane p0 := by
  have h : (run program "vectors.uMinLane" [(Value.ofVec (Value.int false 32) p0)]).run m =
      (fun v => ((Value.int false 32 v), m)) <$> Vectors.uMinLane p0 := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact uMinLane_run p0 m
  rw [raw_run_eq (n := "vectors.uMinLane") (by decide) [(Value.ofVec (Value.int false 32) p0)]]
  exact h

/-- `vectors.vAbs`, as exported. -/
theorem vAbs_raw (p0 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (run rawProgram "vectors.vAbs" [(Value.ofVec (Value.int true 32) p0)]).run m =
      (fun v => ((Value.ofVec (Value.int false 32) v), m)) <$> Vectors.vAbs p0 := by
  have h : (run program "vectors.vAbs" [(Value.ofVec (Value.int true 32) p0)]).run m =
      (fun v => ((Value.ofVec (Value.int false 32) v), m)) <$> Vectors.vAbs p0 := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact vAbs_run p0 m
  rw [raw_run_eq (n := "vectors.vAbs") (by decide) [(Value.ofVec (Value.int true 32) p0)]]
  exact h

/-- `vectors.vBits`, as exported. -/
theorem vBits_raw (p0 : Zig.Vec (BitVec 32) 4) (p1 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (run rawProgram "vectors.vBits" [(Value.ofVec (Value.int false 32) p0), (Value.ofVec (Value.int false 32) p1)]).run m =
      (fun v => ((Value.ofVec (Value.int false 32) v), m)) <$> Vectors.vBits p0 p1 := by
  have h : (run program "vectors.vBits" [(Value.ofVec (Value.int false 32) p0), (Value.ofVec (Value.int false 32) p1)]).run m =
      (fun v => ((Value.ofVec (Value.int false 32) v), m)) <$> Vectors.vBits p0 p1 := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact vBits_run p0 p1 m
  rw [raw_run_eq (n := "vectors.vBits") (by decide) [(Value.ofVec (Value.int false 32) p0), (Value.ofVec (Value.int false 32) p1)]]
  exact h

/-- `vectors.vLess`, as exported. -/
theorem vLess_raw (p0 : Zig.Vec (BitVec 32) 4) (p1 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (run rawProgram "vectors.vLess" [(Value.ofVec (Value.int true 32) p0), (Value.ofVec (Value.int true 32) p1)]).run m =
      (fun v => ((Value.ofVec (Value.int true 32) v), m)) <$> Vectors.vLess p0 p1 := by
  have h : (run program "vectors.vLess" [(Value.ofVec (Value.int true 32) p0), (Value.ofVec (Value.int true 32) p1)]).run m =
      (fun v => ((Value.ofVec (Value.int true 32) v), m)) <$> Vectors.vLess p0 p1 := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact vLess_run p0 p1 m
  rw [raw_run_eq (n := "vectors.vLess") (by decide) [(Value.ofVec (Value.int true 32) p0), (Value.ofVec (Value.int true 32) p1)]]
  exact h

/-- `vectors.vMinMax`, as exported. -/
theorem vMinMax_raw (p0 : Zig.Vec (BitVec 32) 4) (p1 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (run rawProgram "vectors.vMinMax" [(Value.ofVec (Value.int true 32) p0), (Value.ofVec (Value.int true 32) p1)]).run m =
      (fun v => ((Value.ofVec (Value.int true 32) v), m)) <$> Vectors.vMinMax p0 p1 := by
  have h : (run program "vectors.vMinMax" [(Value.ofVec (Value.int true 32) p0), (Value.ofVec (Value.int true 32) p1)]).run m =
      (fun v => ((Value.ofVec (Value.int true 32) v), m)) <$> Vectors.vMinMax p0 p1 := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact vMinMax_run p0 p1 m
  rw [raw_run_eq (n := "vectors.vMinMax") (by decide) [(Value.ofVec (Value.int true 32) p0), (Value.ofVec (Value.int true 32) p1)]]
  exact h

/-- `vectors.vNarrow`, as exported. -/
theorem vNarrow_raw (p0 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (run rawProgram "vectors.vNarrow" [(Value.ofVec (Value.int true 32) p0)]).run m =
      (fun v => ((Value.ofVec (Value.int true 16) v), m)) <$> Vectors.vNarrow p0 := by
  have h : (run program "vectors.vNarrow" [(Value.ofVec (Value.int true 32) p0)]).run m =
      (fun v => ((Value.ofVec (Value.int true 16) v), m)) <$> Vectors.vNarrow p0 := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact vNarrow_run p0 m
  rw [raw_run_eq (n := "vectors.vNarrow") (by decide) [(Value.ofVec (Value.int true 32) p0)]]
  exact h

/-- `vectors.vShift`, as exported. -/
theorem vShift_raw (p0 : Zig.Vec (BitVec 32) 4) (p1 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (run rawProgram "vectors.vShift" [(Value.ofVec (Value.int false 32) p0), (Value.ofVec (Value.int false 32) p1)]).run m =
      (fun v => ((Value.ofVec (Value.int false 32) v), m)) <$> Vectors.vShift p0 p1 := by
  have h : (run program "vectors.vShift" [(Value.ofVec (Value.int false 32) p0), (Value.ofVec (Value.int false 32) p1)]).run m =
      (fun v => ((Value.ofVec (Value.int false 32) v), m)) <$> Vectors.vShift p0 p1 := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact vShift_run p0 p1 m
  rw [raw_run_eq (n := "vectors.vShift") (by decide) [(Value.ofVec (Value.int false 32) p0), (Value.ofVec (Value.int false 32) p1)]]
  exact h

/-- `vectors.xorLanes`, as exported. -/
theorem xorLanes_raw (p0 : Zig.Vec (BitVec 32) 4) (m : Zig.Mem) :
    (run rawProgram "vectors.xorLanes" [(Value.ofVec (Value.int false 32) p0)]).run m =
      (fun v => ((Value.int false 32 v), m)) <$> Vectors.xorLanes p0 := by
  have h : (run program "vectors.xorLanes" [(Value.ofVec (Value.int false 32) p0)]).run m =
      (fun v => ((Value.int false 32 v), m)) <$> Vectors.xorLanes p0 := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact xorLanes_run p0 m
  rw [raw_run_eq (n := "vectors.xorLanes") (by decide) [(Value.ofVec (Value.int false 32) p0)]]
  exact h

end Vectors.AirCert
