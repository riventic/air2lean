-- air2lean AIR semantics certificate (docs/air-semantics.md). Generated; do not edit.
import Air2Lean.Sem
import Air2Lean.SemLocals
import Air2Lean.CertEquations
import Air2Lean.PolicyTable
import Air2Lean.CertCallees
import Air2Lean.CertAnswers
import Air2Lean.CertAsm
import Proofs.Asm.Gen

set_option linter.unusedSimpArgs false

noncomputable section

namespace Asm.AirCert

open Air2Lean Air2Lean.Sem

/-! Certified: `asm.bswap32`, `asm.divmod`, `asm.lzcnt64`, `asm.popcnt64`

Outside the certificate fragment:

(none)

The Canon rewrites that fired on each function (`Raw.canonicalizeTraced`); a certificate
is over the canonical AIR, so they are trusted (docs/air-semantics.md §Canonicalization), but not
by a theorem about an exported function (`_raw`).
A rewrite is not listed where its actual input and output are natively bound (TRU-02) to a
generic theorem (`CanonCertificate.bound`, whose theorems docs/air-semantics.md
§Canonicalization lists); that binding is per function, and the program-level renaming
stays trusted:

* `asm.bswap32` trusted-Canon: none
* `asm.divmod` trusted-Canon: none
* `asm.lzcnt64` trusted-Canon: none
* `asm.popcnt64` trusted-Canon: none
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
"asm.bswap32"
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
(@_root_.Air2Lean.Op.asm
"bswap %[ret]"
@_root_.Bool.false
(@_root_.List.toArray
@_root_.String
(@_root_.List.nil
@_root_.String))
(@_root_.List.toArray
@_root_.Air2Lean.AsmOperand
(@_root_.List.cons
@_root_.Air2Lean.AsmOperand
(@_root_.Air2Lean.AsmOperand.mk
"=r"
"ret"
(@_root_.Option.none
@_root_.Air2Lean.Val))
(@_root_.List.nil
@_root_.Air2Lean.AsmOperand)))
(@_root_.List.toArray
@_root_.Air2Lean.AsmOperand
(@_root_.List.cons
@_root_.Air2Lean.AsmOperand
(@_root_.Air2Lean.AsmOperand.mk
"0"
"x"
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))))
(@_root_.List.nil
@_root_.Air2Lean.AsmOperand)))))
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
"asm.bswap32"
(@_root_.Option.some
@_root_.String
"root")
"asm.bswap32"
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
"asm.divmod"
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
(@_root_.Air2Lean.Val.undef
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
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2)))
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"rem")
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
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0)))
(@_root_.Air2Lean.Op.asm
"xorl %%edx, %%edx\n\tdivl %[b]"
@_root_.Bool.false
(@_root_.List.toArray
@_root_.String
(@_root_.List.nil
@_root_.String))
(@_root_.List.toArray
@_root_.Air2Lean.AsmOperand
(@_root_.List.cons
@_root_.Air2Lean.AsmOperand
(@_root_.Air2Lean.AsmOperand.mk
"={eax}"
"q"
(@_root_.Option.none
@_root_.Air2Lean.Val))
(@_root_.List.cons
@_root_.Air2Lean.AsmOperand
(@_root_.Air2Lean.AsmOperand.mk
"=&{edx}"
"r"
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 2)
(@_root_.instOfNatNat
(nat_lit 2))))))
(@_root_.List.nil
@_root_.Air2Lean.AsmOperand))))
(@_root_.List.toArray
@_root_.Air2Lean.AsmOperand
(@_root_.List.cons
@_root_.Air2Lean.AsmOperand
(@_root_.Air2Lean.AsmOperand.mk
"{eax}"
"a"
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))))
(@_root_.List.cons
@_root_.Air2Lean.AsmOperand
(@_root_.Air2Lean.AsmOperand.mk
"r"
"b"
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1))))))
(@_root_.List.nil
@_root_.Air2Lean.AsmOperand))))))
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
(@_root_.Air2Lean.Op.dbg
(@_root_.Option.some
@_root_.String
"q")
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
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))))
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
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6)))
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
(nat_lit 5)
(@_root_.instOfNatNat
(nat_lit 5))))))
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
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))))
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
(@_root_.Air2Lean.Op.shift
@_root_.Air2Lean.ShiftOp.shl
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))
(@_root_.Air2Lean.Val.int
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 4)
(@_root_.instOfNatNat
(nat_lit 4)))
(@_root_.OfNat.ofNat
@_root_.Int
(nat_lit 32)
(@_root_.instOfNat
(nat_lit 32))))))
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
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 1)
(@_root_.instOfNatNat
(nat_lit 1)))
(@_root_.Air2Lean.Op.bit
@_root_.Air2Lean.BitOp.or
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 7)
(@_root_.instOfNatNat
(nat_lit 7))))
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
(nat_lit 9)
(@_root_.instOfNatNat
(nat_lit 9)))))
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
@_root_.Air2Lean.Inst))))))))))))))))))))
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
(@_root_.Air2Lean.Ty.int
@_root_.Bool.false
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 6)
(@_root_.instOfNatNat
(nat_lit 6))))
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
"asm.divmod"
(@_root_.Option.some
@_root_.String
"root")
"asm.divmod"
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
"asm.lzcnt64"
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
(@_root_.Air2Lean.Op.asm
"lzcnt %[x], %[ret]"
@_root_.Bool.true
(@_root_.List.toArray
@_root_.String
(@_root_.List.cons
@_root_.String
"cc"
(@_root_.List.nil
@_root_.String)))
(@_root_.List.toArray
@_root_.Air2Lean.AsmOperand
(@_root_.List.cons
@_root_.Air2Lean.AsmOperand
(@_root_.Air2Lean.AsmOperand.mk
"=r"
"ret"
(@_root_.Option.none
@_root_.Air2Lean.Val))
(@_root_.List.nil
@_root_.Air2Lean.AsmOperand)))
(@_root_.List.toArray
@_root_.Air2Lean.AsmOperand
(@_root_.List.cons
@_root_.Air2Lean.AsmOperand
(@_root_.Air2Lean.AsmOperand.mk
"r"
"x"
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))))
(@_root_.List.nil
@_root_.Air2Lean.AsmOperand)))))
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
"asm.lzcnt64"
(@_root_.Option.some
@_root_.String
"root")
"asm.lzcnt64"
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
"asm.popcnt64"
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
(@_root_.Air2Lean.Op.asm
"popcnt %[x], %[ret]"
@_root_.Bool.false
(@_root_.List.toArray
@_root_.String
(@_root_.List.nil
@_root_.String))
(@_root_.List.toArray
@_root_.Air2Lean.AsmOperand
(@_root_.List.cons
@_root_.Air2Lean.AsmOperand
(@_root_.Air2Lean.AsmOperand.mk
"=r"
"ret"
(@_root_.Option.none
@_root_.Air2Lean.Val))
(@_root_.List.nil
@_root_.Air2Lean.AsmOperand)))
(@_root_.List.toArray
@_root_.Air2Lean.AsmOperand
(@_root_.List.cons
@_root_.Air2Lean.AsmOperand
(@_root_.Air2Lean.AsmOperand.mk
"r"
"x"
(@_root_.Option.some
@_root_.Air2Lean.Val
(@_root_.Air2Lean.Val.inst
(@_root_.OfNat.ofNat
@_root_.Nat
(nat_lit 0)
(@_root_.instOfNatNat
(nat_lit 0))))))
(@_root_.List.nil
@_root_.Air2Lean.AsmOperand)))))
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
"asm.popcnt64"
(@_root_.Option.some
@_root_.String
"root")
"asm.popcnt64"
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

/-- A block of `asm.bswap32`, answered by `Asm.airIsa_4047002312`. -/
def asmRow_0 : AsmRow := ({ dialect := { version := Air2Lean.ZigVersion.v0_16_0, arch := "x86_64", os := "linux", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["64bit", "cmov", "cx8", "fxsr", "idivq_to_divl", "macrofusion", "mmx", "nopl", "slow_3ops_lea", "slow_incdec", "sse", "sse2", "vzeroupper", "x87"], linkLibc := (some false), floatSemantics := Air2Lean.FloatSemantics.ieee }, source := "bswap %[ret]", outputs := #[{ constraint := "=r", name := "ret", ref := none }], inputs := #[{ constraint := "0", name := "x", ref := none }], outBits := #[32], inBits := #[32], clobbers := #[], regions := [] },
  fun regs bytes => match regs, bytes with
    | [i0], [] => pure { outs := [(Asm.airIsa_4047002312 (i0.setWidth 32)).setWidth 128], written := [] }
    | _, _ => Sem.stuck)

/-- A block of `asm.divmod`, answered by `Asm.airIsa_1427710073`. -/
def asmRow_1 : AsmRow := ({ dialect := { version := Air2Lean.ZigVersion.v0_16_0, arch := "x86_64", os := "linux", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["64bit", "cmov", "cx8", "fxsr", "idivq_to_divl", "macrofusion", "mmx", "nopl", "slow_3ops_lea", "slow_incdec", "sse", "sse2", "vzeroupper", "x87"], linkLibc := (some false), floatSemantics := Air2Lean.FloatSemantics.ieee }, source := "xorl %%edx, %%edx\n\tdivl %[b]", outputs := #[{ constraint := "={eax}", name := "q", ref := none }, { constraint := "=&{edx}", name := "r", ref := none }], inputs := #[{ constraint := "{eax}", name := "a", ref := none }, { constraint := "r", name := "b", ref := none }], outBits := #[32, 32], inBits := #[32, 32], clobbers := #[], regions := [] },
  fun regs bytes => match regs, bytes with
    | [i0, i1], [] => Zig.Asm.isaFault (Asm.airIsa_1427710073_fault (i0.setWidth 32) (i1.setWidth 32)) { outs := [(Asm.airIsa_1427710073 (i0.setWidth 32) (i1.setWidth 32)).1.setWidth 128, (Asm.airIsa_1427710073 (i0.setWidth 32) (i1.setWidth 32)).2.setWidth 128], written := [] }
    | _, _ => Sem.stuck)

/-- A block of `asm.lzcnt64`, answered by `Asm.airIsa_2374379008`. -/
def asmRow_2 : AsmRow := ({ dialect := { version := Air2Lean.ZigVersion.v0_16_0, arch := "x86_64", os := "linux", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["64bit", "cmov", "cx8", "fxsr", "idivq_to_divl", "macrofusion", "mmx", "nopl", "slow_3ops_lea", "slow_incdec", "sse", "sse2", "vzeroupper", "x87"], linkLibc := (some false), floatSemantics := Air2Lean.FloatSemantics.ieee }, source := "lzcnt %[x], %[ret]", outputs := #[{ constraint := "=r", name := "ret", ref := none }], inputs := #[{ constraint := "r", name := "x", ref := none }], outBits := #[64], inBits := #[64], clobbers := #["cc"], regions := [] },
  fun regs bytes => match regs, bytes with
    | [i0], [] => pure { outs := [(Asm.airIsa_2374379008 (i0.setWidth 64)).setWidth 128], written := [] }
    | _, _ => Sem.stuck)

/-- A block of `asm.popcnt64`, answered by `Asm.airIsa_103692153`. -/
def asmRow_3 : AsmRow := ({ dialect := { version := Air2Lean.ZigVersion.v0_16_0, arch := "x86_64", os := "linux", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["64bit", "cmov", "cx8", "fxsr", "idivq_to_divl", "macrofusion", "mmx", "nopl", "slow_3ops_lea", "slow_incdec", "sse", "sse2", "vzeroupper", "x87"], linkLibc := (some false), floatSemantics := Air2Lean.FloatSemantics.ieee }, source := "popcnt %[x], %[ret]", outputs := #[{ constraint := "=r", name := "ret", ref := none }], inputs := #[{ constraint := "r", name := "x", ref := none }], outBits := #[64], inBits := #[64], clobbers := #[], regions := [] },
  fun regs bytes => match regs, bytes with
    | [i0], [] => pure { outs := [(Asm.airIsa_103692153 (i0.setWidth 64)).setWidth 128], written := [] }
    | _, _ => Sem.stuck)

/-- The function of each assembly block of the certified functions. A block without a row is stuck. -/
def asmRows : List AsmRow := [asmRow_0, asmRow_1, asmRow_2, asmRow_3]

/-- The complete original translation input, before certificate selection. -/
def program : _root_.Air2Lean.Program := { funcs := #[source_0, source_1, source_2, source_3], asm := .table asmRows, models := (@_root_.List.toArray
@_root_.Air2Lean.ModelBinding
(@_root_.List.nil
@_root_.Air2Lean.ModelBinding)) }

theorem asm_0 (i0 : BitVec 128) :
    program.asm { dialect := { version := Air2Lean.ZigVersion.v0_16_0, arch := "x86_64", os := "linux", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["64bit", "cmov", "cx8", "fxsr", "idivq_to_divl", "macrofusion", "mmx", "nopl", "slow_3ops_lea", "slow_incdec", "sse", "sse2", "vzeroupper", "x87"], linkLibc := (some false), floatSemantics := Air2Lean.FloatSemantics.ieee }, source := "bswap %[ret]", outputs := #[{ constraint := "=r", name := "ret", ref := none }], inputs := #[{ constraint := "0", name := "x", ref := none }], outBits := #[32], inBits := #[32], clobbers := #[], regions := [] } [i0] [] =
      pure { outs := [(Asm.airIsa_4047002312 (i0.setWidth 32)).setWidth 128], written := [] } :=
  AsmRun.answer (rows := asmRows) (r := asmRow_0) rfl rfl (AsmRun.table_here asmRow_0 [asmRow_1, asmRow_2, asmRow_3]) [i0] []

theorem asm_1 (i0 i1 : BitVec 128) :
    program.asm { dialect := { version := Air2Lean.ZigVersion.v0_16_0, arch := "x86_64", os := "linux", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["64bit", "cmov", "cx8", "fxsr", "idivq_to_divl", "macrofusion", "mmx", "nopl", "slow_3ops_lea", "slow_incdec", "sse", "sse2", "vzeroupper", "x87"], linkLibc := (some false), floatSemantics := Air2Lean.FloatSemantics.ieee }, source := "xorl %%edx, %%edx\n\tdivl %[b]", outputs := #[{ constraint := "={eax}", name := "q", ref := none }, { constraint := "=&{edx}", name := "r", ref := none }], inputs := #[{ constraint := "{eax}", name := "a", ref := none }, { constraint := "r", name := "b", ref := none }], outBits := #[32, 32], inBits := #[32, 32], clobbers := #[], regions := [] } [i0, i1] [] =
      Zig.Asm.isaFault (Asm.airIsa_1427710073_fault (i0.setWidth 32) (i1.setWidth 32)) { outs := [(Asm.airIsa_1427710073 (i0.setWidth 32) (i1.setWidth 32)).1.setWidth 128, (Asm.airIsa_1427710073 (i0.setWidth 32) (i1.setWidth 32)).2.setWidth 128], written := [] } :=
  AsmRun.answer (rows := asmRows) (r := asmRow_1) rfl rfl ((AsmRun.table_next (by decide +kernel)).trans (AsmRun.table_here asmRow_1 [asmRow_2, asmRow_3])) [i0, i1] []

theorem asm_2 (i0 : BitVec 128) :
    program.asm { dialect := { version := Air2Lean.ZigVersion.v0_16_0, arch := "x86_64", os := "linux", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["64bit", "cmov", "cx8", "fxsr", "idivq_to_divl", "macrofusion", "mmx", "nopl", "slow_3ops_lea", "slow_incdec", "sse", "sse2", "vzeroupper", "x87"], linkLibc := (some false), floatSemantics := Air2Lean.FloatSemantics.ieee }, source := "lzcnt %[x], %[ret]", outputs := #[{ constraint := "=r", name := "ret", ref := none }], inputs := #[{ constraint := "r", name := "x", ref := none }], outBits := #[64], inBits := #[64], clobbers := #["cc"], regions := [] } [i0] [] =
      pure { outs := [(Asm.airIsa_2374379008 (i0.setWidth 64)).setWidth 128], written := [] } :=
  AsmRun.answer (rows := asmRows) (r := asmRow_2) rfl rfl ((AsmRun.table_next (by decide +kernel)).trans ((AsmRun.table_next (by decide +kernel)).trans (AsmRun.table_here asmRow_2 [asmRow_3]))) [i0] []

theorem asm_3 (i0 : BitVec 128) :
    program.asm { dialect := { version := Air2Lean.ZigVersion.v0_16_0, arch := "x86_64", os := "linux", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["64bit", "cmov", "cx8", "fxsr", "idivq_to_divl", "macrofusion", "mmx", "nopl", "slow_3ops_lea", "slow_incdec", "sse", "sse2", "vzeroupper", "x87"], linkLibc := (some false), floatSemantics := Air2Lean.FloatSemantics.ieee }, source := "popcnt %[x], %[ret]", outputs := #[{ constraint := "=r", name := "ret", ref := none }], inputs := #[{ constraint := "r", name := "x", ref := none }], outBits := #[64], inBits := #[64], clobbers := #[], regions := [] } [i0] [] =
      pure { outs := [(Asm.airIsa_103692153 (i0.setWidth 64)).setWidth 128], written := [] } :=
  AsmRun.answer (rows := asmRows) (r := asmRow_3) rfl rfl ((AsmRun.table_next (by decide +kernel)).trans ((AsmRun.table_next (by decide +kernel)).trans ((AsmRun.table_next (by decide +kernel)).trans (AsmRun.table_here asmRow_3 [])))) [i0] []

theorem asmRw_0 : AsmOperand.isReadWrite { constraint := "=r", name := "ret", ref := none } = false := by decide +kernel
theorem asmRw_1 : AsmOperand.isReadWrite { constraint := "={eax}", name := "q", ref := none } = false := by decide +kernel
theorem asmRw_2 : AsmOperand.isReadWrite { constraint := "=&{edx}", name := "r", ref := none } = false := by decide +kernel
attribute [local air_sem] asm_0 asm_1 asm_2 asm_3 asmRw_0 asmRw_1 asmRw_2 Zig.Asm.isaFault_eq

/-- The program has no registry model (`Sem.Models`). -/
instance : Models program := .empty rfl

/-- A number for each name that the step policies of `program` read (`Eval.nameCode`). -/
def policies_codes : List Nat :=
  [496131177236713491816444, 64362893078819470130841852, 66891619763880696665998863, 17191146279314461325404486009]

theorem policies_row_0 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_0
    ⟨1, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_1 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_1
    ⟨0, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_2 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_2
    ⟨2, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem policies_row_3 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) source_3
    ⟨3, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

/-- The rows of the functions of `program`. -/
def policies_rows : List _root_.Air2Lean.Eval.Fn :=
  [⟨1, false, false, false, false, [], [], []⟩,
    ⟨0, false, false, false, false, [], [], []⟩,
    ⟨2, false, false, false, false, [], [], []⟩,
    ⟨3, false, false, false, false, [], [], []⟩]

theorem policies_table : _root_.Air2Lean.Eval.policies policies_codes.length policies_rows [] [] =
    [⟨false, false, false⟩,
      ⟨false, false, false⟩,
      ⟨false, false, false⟩,
      ⟨false, false, false⟩] :=
  _root_.Air2Lean.Eval.policies_of (by decide +kernel)

theorem policies_order : _root_.Air2Lean.Eval.increasing policies_codes = true := by decide +kernel

theorem policies_all : _root_.Air2Lean.Eval.Rows policies_codes (_root_.Air2Lean.Eval.refs program.funcs) program.funcs.toList policies_rows :=
  ⟨policies_row_0, policies_row_1, policies_row_2, policies_row_3, trivial⟩

theorem policies_names : (program.funcs.toList.map (·.name)).Nodup :=
  _root_.Air2Lean.Eval.names_nodup policies_order policies_all (by decide +kernel)

theorem policies : program.tickPolicies =
    #[("asm.bswap32", { loop := false, entry := false, frame := false }),
      ("asm.divmod", { loop := false, entry := false, frame := false }),
      ("asm.lzcnt64", { loop := false, entry := false, frame := false }),
      ("asm.popcnt64", { loop := false, entry := false, frame := false })] :=
  _root_.Air2Lean.Eval.tickPolicies_of policies_order rfl policies_all
    (by decide +kernel) (by decide +kernel) rfl policies_table

/-- The decoded canonical AIR of `asm.bswap32` in the original program. -/
def air_bswap32 : _root_.Air2Lean.Func := source_0

theorem lookup_bswap32 : program.lookup "asm.bswap32" = some air_bswap32 :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 0 rfl rfl
theorem tick_bswap32 : program.tickPolicy "asm.bswap32" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 0 rfl
theorem policy_bswap32 : program.ticked "asm.bswap32" = false := congrArg _root_.Air2Lean.TickPolicy.loop tick_bswap32
theorem entry_bswap32 : program.entryTicked "asm.bswap32" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_bswap32
theorem frame_bswap32 : program.framed "asm.bswap32" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_bswap32

/-- The decoded canonical AIR of `asm.divmod` in the original program. -/
def air_divmod : _root_.Air2Lean.Func := source_1

theorem lookup_divmod : program.lookup "asm.divmod" = some air_divmod :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 1 rfl rfl
theorem tick_divmod : program.tickPolicy "asm.divmod" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 1 rfl
theorem policy_divmod : program.ticked "asm.divmod" = false := congrArg _root_.Air2Lean.TickPolicy.loop tick_divmod
theorem entry_divmod : program.entryTicked "asm.divmod" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_divmod
theorem frame_divmod : program.framed "asm.divmod" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_divmod

/-- The decoded canonical AIR of `asm.lzcnt64` in the original program. -/
def air_lzcnt64 : _root_.Air2Lean.Func := source_2

theorem lookup_lzcnt64 : program.lookup "asm.lzcnt64" = some air_lzcnt64 :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 2 rfl rfl
theorem tick_lzcnt64 : program.tickPolicy "asm.lzcnt64" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 2 rfl
theorem policy_lzcnt64 : program.ticked "asm.lzcnt64" = false := congrArg _root_.Air2Lean.TickPolicy.loop tick_lzcnt64
theorem entry_lzcnt64 : program.entryTicked "asm.lzcnt64" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_lzcnt64
theorem frame_lzcnt64 : program.framed "asm.lzcnt64" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_lzcnt64

/-- The decoded canonical AIR of `asm.popcnt64` in the original program. -/
def air_popcnt64 : _root_.Air2Lean.Func := source_3

theorem lookup_popcnt64 : program.lookup "asm.popcnt64" = some air_popcnt64 :=
  _root_.Air2Lean.Eval.lookup_of_place policies_names 3 rfl rfl
theorem tick_popcnt64 : program.tickPolicy "asm.popcnt64" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies policies 3 rfl
theorem policy_popcnt64 : program.ticked "asm.popcnt64" = false := congrArg _root_.Air2Lean.TickPolicy.loop tick_popcnt64
theorem entry_popcnt64 : program.entryTicked "asm.popcnt64" = false := congrArg _root_.Air2Lean.TickPolicy.entry tick_popcnt64
theorem frame_popcnt64 : program.framed "asm.popcnt64" = false := congrArg _root_.Air2Lean.TickPolicy.frame tick_popcnt64

theorem air_bswap32_name : air_bswap32.name = "asm.bswap32" := rfl
theorem air_bswap32_dialect : air_bswap32.dialect = { version := Air2Lean.ZigVersion.v0_16_0, arch := "x86_64", os := "linux", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["64bit", "cmov", "cx8", "fxsr", "idivq_to_divl", "macrofusion", "mmx", "nopl", "slow_3ops_lea", "slow_incdec", "sse", "sse2", "vzeroupper", "x87"], linkLibc := (some false), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_bswap32_body : air_bswap32.body =
  #[⟨0, 0, (.arg 0)⟩,
    ⟨3, 1, (.line 2)⟩,
    ⟨1, 0, (.asm "bswap %[ret]" false #[] #[{ constraint := "=r", name := "ret", ref := none }] #[{ constraint := "0", name := "x", ref := (some (.inst 0)) }])⟩,
    ⟨4, 1, (.line 2)⟩,
    ⟨2, 2, (.ret (.inst 1))⟩] := rfl
theorem air_bswap32_types : air_bswap32.types = #[(.int false 32), .void, .noreturn] := rfl
theorem air_bswap32_layouts : air_bswap32.layouts = #[{ size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_bswap32_params : air_bswap32.params = #[0] := rfl
theorem air_bswap32_abiCalls : air_bswap32.abiCalls = #[] := (rfl)
theorem air_bswap32_ioModel : air_bswap32.ioModel = .std := rfl
attribute [local air_sem] air_bswap32_name air_bswap32_dialect air_bswap32_body air_bswap32_types air_bswap32_layouts air_bswap32_params air_bswap32_abiCalls air_bswap32_ioModel


theorem air_bswap32_slots : slotsOf air_bswap32 = [] := slotsOf_flat 1 (by decide +kernel)
attribute [local air_sem ↓] air_bswap32_slots

theorem air_bswap32_asm1 (run : AsmRun) (env : Env) (cells : InstId → Option Value) :
    evalAsm run air_bswap32 env cells ⟨1, 0, (.asm "bswap %[ret]" false #[] #[{ constraint := "=r", name := "ret", ref := none }] #[{ constraint := "0", name := "x", ref := (some (.inst 0)) }])⟩ =
      evalAsmAs run air_bswap32 env cells 0 .isa [] [] "bswap %[ret]" #[]
        #[{ constraint := "=r", name := "ret", ref := none }] #[{ constraint := "0", name := "x", ref := (some (.inst 0)) }] :=
  evalAsm_entry .isa [] [] (by decide +kernel) run env cells 1
attribute [local air_sem] air_bswap32_asm1

theorem air_divmod_name : air_divmod.name = "asm.divmod" := rfl
theorem air_divmod_dialect : air_divmod.dialect = { version := Air2Lean.ZigVersion.v0_16_0, arch := "x86_64", os := "linux", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["64bit", "cmov", "cx8", "fxsr", "idivq_to_divl", "macrofusion", "mmx", "nopl", "slow_3ops_lea", "slow_incdec", "sse", "sse2", "vzeroupper", "x87"], linkLibc := (some false), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_divmod_body : air_divmod.body =
  #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 0, (.arg 1)⟩,
    ⟨11, 2, (.line 2)⟩,
    ⟨2, 3, .alloc⟩,
    ⟨3, 2, (.store (.inst 2) (.undef 0))⟩,
    ⟨12, 2, (.dbg (some "rem") (some (.inst 2)))⟩,
    ⟨13, 2, (.line 3)⟩,
    ⟨4, 0, (.asm "xorl %%edx, %%edx\n\tdivl %[b]" false #[] #[{ constraint := "={eax}", name := "q", ref := none }, { constraint := "=&{edx}", name := "r", ref := (some (.inst 2)) }] #[{ constraint := "{eax}", name := "a", ref := (some (.inst 0)) }, { constraint := "r", name := "b", ref := (some (.inst 1)) }])⟩,
    ⟨14, 2, (.dbg (some "q") (some (.inst 4)))⟩,
    ⟨15, 2, (.line 9)⟩,
    ⟨5, 0, (.load (.inst 2))⟩,
    ⟨6, 1, (.intCast false (.inst 5))⟩,
    ⟨16, 2, (.line 9)⟩,
    ⟨7, 1, (.shift .shl (.inst 6) (.int 4 (32 : Int)))⟩,
    ⟨8, 1, (.intCast false (.inst 4))⟩,
    ⟨9, 1, (.bit .or (.inst 7) (.inst 8))⟩,
    ⟨17, 2, (.line 9)⟩,
    ⟨10, 5, (.ret (.inst 9))⟩] := rfl
theorem air_divmod_types : air_divmod.types = #[(.int false 32), (.int false 64), .void, (.ptr "one" false 0), (.int false 6), .noreturn] := rfl
theorem air_divmod_layouts : air_divmod.layouts = #[{ size := (some 4), align := (some 4), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 8), align := (some 8), offsets := #[], ptrAlign := (some 4), sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 1), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_divmod_params : air_divmod.params = #[0, 0] := rfl
theorem air_divmod_abiCalls : air_divmod.abiCalls = #[] := (rfl)
theorem air_divmod_ioModel : air_divmod.ioModel = .std := rfl
attribute [local air_sem] air_divmod_name air_divmod_dialect air_divmod_body air_divmod_types air_divmod_layouts air_divmod_params air_divmod_abiCalls air_divmod_ioModel


theorem air_divmod_slots : slotsOf air_divmod = [] := slotsOf_flat 1 (by decide +kernel)
theorem air_divmod_reg2 : regAlloc air_divmod 2 3 = true := regAlloc_flat 1 (by decide +kernel)
attribute [local air_sem ↓] air_divmod_slots air_divmod_reg2
attribute [local air_sem] air_divmod_reg2

theorem air_divmod_asm4 (run : AsmRun) (env : Env) (cells : InstId → Option Value) :
    evalAsm run air_divmod env cells ⟨4, 0, (.asm "xorl %%edx, %%edx\n\tdivl %[b]" false #[] #[{ constraint := "={eax}", name := "q", ref := none }, { constraint := "=&{edx}", name := "r", ref := (some (.inst 2)) }] #[{ constraint := "{eax}", name := "a", ref := (some (.inst 0)) }, { constraint := "r", name := "b", ref := (some (.inst 1)) }])⟩ =
      evalAsmAs run air_divmod env cells 0 .isa [] [] "xorl %%edx, %%edx\n\tdivl %[b]" #[]
        #[{ constraint := "={eax}", name := "q", ref := none }, { constraint := "=&{edx}", name := "r", ref := (some (.inst 2)) }] #[{ constraint := "{eax}", name := "a", ref := (some (.inst 0)) }, { constraint := "r", name := "b", ref := (some (.inst 1)) }] :=
  evalAsm_entry .isa [] [] (by decide +kernel) run env cells 4
attribute [local air_sem] air_divmod_asm4

theorem air_lzcnt64_name : air_lzcnt64.name = "asm.lzcnt64" := rfl
theorem air_lzcnt64_dialect : air_lzcnt64.dialect = { version := Air2Lean.ZigVersion.v0_16_0, arch := "x86_64", os := "linux", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["64bit", "cmov", "cx8", "fxsr", "idivq_to_divl", "macrofusion", "mmx", "nopl", "slow_3ops_lea", "slow_incdec", "sse", "sse2", "vzeroupper", "x87"], linkLibc := (some false), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_lzcnt64_body : air_lzcnt64.body =
  #[⟨0, 0, (.arg 0)⟩,
    ⟨3, 1, (.line 2)⟩,
    ⟨1, 0, (.asm "lzcnt %[x], %[ret]" true #["cc"] #[{ constraint := "=r", name := "ret", ref := none }] #[{ constraint := "r", name := "x", ref := (some (.inst 0)) }])⟩,
    ⟨4, 1, (.line 2)⟩,
    ⟨2, 2, (.ret (.inst 1))⟩] := rfl
theorem air_lzcnt64_types : air_lzcnt64.types = #[(.int false 64), .void, .noreturn] := rfl
theorem air_lzcnt64_layouts : air_lzcnt64.layouts = #[{ size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_lzcnt64_params : air_lzcnt64.params = #[0] := rfl
theorem air_lzcnt64_abiCalls : air_lzcnt64.abiCalls = #[] := (rfl)
theorem air_lzcnt64_ioModel : air_lzcnt64.ioModel = .std := rfl
attribute [local air_sem] air_lzcnt64_name air_lzcnt64_dialect air_lzcnt64_body air_lzcnt64_types air_lzcnt64_layouts air_lzcnt64_params air_lzcnt64_abiCalls air_lzcnt64_ioModel


theorem air_lzcnt64_slots : slotsOf air_lzcnt64 = [] := slotsOf_flat 1 (by decide +kernel)
attribute [local air_sem ↓] air_lzcnt64_slots

theorem air_lzcnt64_asm1 (run : AsmRun) (env : Env) (cells : InstId → Option Value) :
    evalAsm run air_lzcnt64 env cells ⟨1, 0, (.asm "lzcnt %[x], %[ret]" true #["cc"] #[{ constraint := "=r", name := "ret", ref := none }] #[{ constraint := "r", name := "x", ref := (some (.inst 0)) }])⟩ =
      evalAsmAs run air_lzcnt64 env cells 0 .isa [] [] "lzcnt %[x], %[ret]" #["cc"]
        #[{ constraint := "=r", name := "ret", ref := none }] #[{ constraint := "r", name := "x", ref := (some (.inst 0)) }] :=
  evalAsm_entry .isa [] [] (by decide +kernel) run env cells 1
attribute [local air_sem] air_lzcnt64_asm1

theorem air_popcnt64_name : air_popcnt64.name = "asm.popcnt64" := rfl
theorem air_popcnt64_dialect : air_popcnt64.dialect = { version := Air2Lean.ZigVersion.v0_16_0, arch := "x86_64", os := "linux", ptrBytes := 8, endian := Air2Lean.Endian.little, errorSetBits := 16, backend := "stage2_llvm", buildMode := "ReleaseSafe", noLibc := false, features := #["64bit", "cmov", "cx8", "fxsr", "idivq_to_divl", "macrofusion", "mmx", "nopl", "slow_3ops_lea", "slow_incdec", "sse", "sse2", "vzeroupper", "x87"], linkLibc := (some false), floatSemantics := Air2Lean.FloatSemantics.ieee } := rfl
theorem air_popcnt64_body : air_popcnt64.body =
  #[⟨0, 0, (.arg 0)⟩,
    ⟨3, 1, (.line 2)⟩,
    ⟨1, 0, (.asm "popcnt %[x], %[ret]" false #[] #[{ constraint := "=r", name := "ret", ref := none }] #[{ constraint := "r", name := "x", ref := (some (.inst 0)) }])⟩,
    ⟨4, 1, (.line 2)⟩,
    ⟨2, 2, (.ret (.inst 1))⟩] := rfl
theorem air_popcnt64_types : air_popcnt64.types = #[(.int false 64), .void, .noreturn] := rfl
theorem air_popcnt64_layouts : air_popcnt64.layouts = #[{ size := (some 8), align := (some 8), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := (some 0), align := (some 1), offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }, { size := none, align := none, offsets := #[], ptrAlign := none, sentinel := false, sentinelByte := none, isVolatile := false, allowzero := false, hostSize := 0, bitOffset := 0, packedLanes := false, vectorIndex := none, runtimeLane := false, vectorIndexExported := false }] := rfl
theorem air_popcnt64_params : air_popcnt64.params = #[0] := rfl
theorem air_popcnt64_abiCalls : air_popcnt64.abiCalls = #[] := (rfl)
theorem air_popcnt64_ioModel : air_popcnt64.ioModel = .std := rfl
attribute [local air_sem] air_popcnt64_name air_popcnt64_dialect air_popcnt64_body air_popcnt64_types air_popcnt64_layouts air_popcnt64_params air_popcnt64_abiCalls air_popcnt64_ioModel


theorem air_popcnt64_slots : slotsOf air_popcnt64 = [] := slotsOf_flat 1 (by decide +kernel)
attribute [local air_sem ↓] air_popcnt64_slots

theorem air_popcnt64_asm1 (run : AsmRun) (env : Env) (cells : InstId → Option Value) :
    evalAsm run air_popcnt64 env cells ⟨1, 0, (.asm "popcnt %[x], %[ret]" false #[] #[{ constraint := "=r", name := "ret", ref := none }] #[{ constraint := "r", name := "x", ref := (some (.inst 0)) }])⟩ =
      evalAsmAs run air_popcnt64 env cells 0 .isa [] [] "popcnt %[x], %[ret]" #[]
        #[{ constraint := "=r", name := "ret", ref := none }] #[{ constraint := "r", name := "x", ref := (some (.inst 0)) }] :=
  evalAsm_entry .isa [] [] (by decide +kernel) run env cells 1
attribute [local air_sem] air_popcnt64_asm1


/-- The certified functions, by fully qualified name. -/
def table : Table := [
  "asm.bswap32",
  "asm.divmod",
  "asm.lzcnt64",
  "asm.popcnt64"]

def genArms : List (String × (List Value → Zig.MemM Value)) := [
  ("asm.bswap32", fun args =>
    StateT.lift ((fun v => (Value.int false 32 v)) <$> Asm.bswap32 ((args.getD 0 .void).toBV 32))),
  ("asm.divmod", fun args =>
    StateT.lift ((fun v => (Value.int false 64 v)) <$> Asm.divmod ((args.getD 0 .void).toBV 32) ((args.getD 1 .void).toBV 32))),
  ("asm.lzcnt64", fun args =>
    StateT.lift ((fun v => (Value.int false 64 v)) <$> Asm.lzcnt64 ((args.getD 0 .void).toBV 64))),
  ("asm.popcnt64", fun args =>
    StateT.lift ((fun v => (Value.int false 64 v)) <$> Asm.popcnt64 ((args.getD 0 .void).toBV 64)))]

theorem gen_names : (genArms.map (·.1)).Nodup :=
  names_of (names := ["asm.bswap32", "asm.divmod", "asm.lzcnt64", "asm.popcnt64"]) rfl (by decide +kernel)

/-- The generated definitions as a call oracle (arguments decoded by type). -/
def gen : Oracle := answer (fun _ _ => StateT.lift stuck) genArms

@[local air_sem] theorem gen_at_0 (args : List Value) : gen "asm.bswap32" args =
    StateT.lift ((fun v => (Value.int false 32 v)) <$> Asm.bswap32 ((args.getD 0 .void).toBV 32)) :=
  answer_at gen_names 0 rfl args
@[local air_sem] theorem gen_at_1 (args : List Value) : gen "asm.divmod" args =
    StateT.lift ((fun v => (Value.int false 64 v)) <$> Asm.divmod ((args.getD 0 .void).toBV 32) ((args.getD 1 .void).toBV 32)) :=
  answer_at gen_names 1 rfl args
@[local air_sem] theorem gen_at_2 (args : List Value) : gen "asm.lzcnt64" args =
    StateT.lift ((fun v => (Value.int false 64 v)) <$> Asm.lzcnt64 ((args.getD 0 .void).toBV 64)) :=
  answer_at gen_names 2 rfl args
@[local air_sem] theorem gen_at_3 (args : List Value) : gen "asm.popcnt64" args =
    StateT.lift ((fun v => (Value.int false 64 v)) <$> Asm.popcnt64 ((args.getD 0 .void).toBV 64)) :=
  answer_at gen_names 3 rfl args

/-- `asm.bswap32`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem bswap32_step (call : Oracle) (p0 : BitVec 32) (m : Zig.Mem) :
    (execFunc program call air_bswap32 [(Value.int false 32 p0)]).run m =
      (fun v => ((Value.int false 32 v), m)) <$> Asm.bswap32 p0 := by
  conv => rhs; rw [Asm.bswap32]
  simp (maxSteps := 2000000) only [air_sem, policy_bswap32, entry_bswap32, frame_bswap32, source_0]

theorem bswap32_fix (args : List Value)
    (h : argsOk air_bswap32 air_bswap32.params.toList args = true) :
    execFunc program gen air_bswap32 args = gen "asm.bswap32" args := by
  replace h : argsOk air_bswap32 [0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOk (.int false 32) v0 = true := h0
  rw [valOk_int h0]
  refine StateT.ext fun m => ?_
  rw [bswap32_step gen (v0.toBV 32)]
  simp only [air_sem]

set_option maxHeartbeats 400000 in
/-- `asm.divmod`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem divmod_step (call : Oracle) (p0 : BitVec 32) (p1 : BitVec 32) (m : Zig.Mem) :
    (execFunc program call air_divmod [(Value.int false 32 p0), (Value.int false 32 p1)]).run m =
      (fun v => ((Value.int false 64 v), m)) <$> Asm.divmod p0 p1 := by
  conv => rhs; rw [Asm.divmod]
  simp (maxSteps := 2000000) only [air_sem, policy_divmod, entry_divmod, frame_divmod, source_1]

theorem divmod_fix (args : List Value)
    (h : argsOk air_divmod air_divmod.params.toList args = true) :
    execFunc program gen air_divmod args = gen "asm.divmod" args := by
  replace h : argsOk air_divmod [0, 0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain ⟨v1, args, rfl, h1, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOk (.int false 32) v0 = true := h0
  rw [valOk_int h0]
  replace h1 : valOk (.int false 32) v1 = true := h1
  rw [valOk_int h1]
  refine StateT.ext fun m => ?_
  rw [divmod_step gen (v0.toBV 32) (v1.toBV 32)]
  simp only [air_sem]

/-- `asm.lzcnt64`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem lzcnt64_step (call : Oracle) (p0 : BitVec 64) (m : Zig.Mem) :
    (execFunc program call air_lzcnt64 [(Value.int false 64 p0)]).run m =
      (fun v => ((Value.int false 64 v), m)) <$> Asm.lzcnt64 p0 := by
  conv => rhs; rw [Asm.lzcnt64]
  simp (maxSteps := 2000000) only [air_sem, policy_lzcnt64, entry_lzcnt64, frame_lzcnt64, source_2]

theorem lzcnt64_fix (args : List Value)
    (h : argsOk air_lzcnt64 air_lzcnt64.params.toList args = true) :
    execFunc program gen air_lzcnt64 args = gen "asm.lzcnt64" args := by
  replace h : argsOk air_lzcnt64 [0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOk (.int false 64) v0 = true := h0
  rw [valOk_int h0]
  refine StateT.ext fun m => ?_
  rw [lzcnt64_step gen (v0.toBV 64)]
  simp only [air_sem]

/-- `asm.popcnt64`: the AIR semantics of the decoded function (under any call oracle) equals the generated definition. -/
theorem popcnt64_step (call : Oracle) (p0 : BitVec 64) (m : Zig.Mem) :
    (execFunc program call air_popcnt64 [(Value.int false 64 p0)]).run m =
      (fun v => ((Value.int false 64 v), m)) <$> Asm.popcnt64 p0 := by
  conv => rhs; rw [Asm.popcnt64]
  simp (maxSteps := 2000000) only [air_sem, policy_popcnt64, entry_popcnt64, frame_popcnt64, source_3]

theorem popcnt64_fix (args : List Value)
    (h : argsOk air_popcnt64 air_popcnt64.params.toList args = true) :
    execFunc program gen air_popcnt64 args = gen "asm.popcnt64" args := by
  replace h : argsOk air_popcnt64 [0] args = true := h
  obtain ⟨v0, args, rfl, h0, h⟩ := argsOk_cons h
  obtain rfl := argsOk_nil h
  replace h0 : valOk (.int false 64) v0 = true := h0
  rw [valOk_int h0]
  refine StateT.ext fun m => ?_
  rw [popcnt64_step gen (v0.toBV 64)]
  simp only [air_sem]

/-- The generated program satisfies every certified function's AIR equation. -/
theorem gen_fixpoint : Fixpoint program gen table :=
  ⟨(by intro f args hp ha; rw [lookup_bswap32] at hp; cases hp; exact bswap32_fix args ha), (by intro f args hp ha; rw [lookup_divmod] at hp; cases hp; exact divmod_fix args ha), (by intro f args hp ha; rw [lookup_lzcnt64] at hp; cases hp; exact lzcnt64_fix args ha), (by intro f args hp ha; rw [lookup_popcnt64] at hp; cases hp; exact popcnt64_fix args ha), trivial⟩

/-- The AIR semantics restricted to the certified names, using the complete original
program's lookup and cost policy, is below the
generated program: every terminating AIR behaviour is the generated definition's. -/
theorem run_le_gen : Lean.Order.PartialOrder.rel (runOn program table) gen :=
  run_le_of_table gen_fixpoint

/-- `asm.bswap32` makes no certified call: its AIR semantics equals the generated definition. -/
theorem bswap32_run (p0 : BitVec 32) (m : Zig.Mem) :
    (runOn program table "asm.bswap32" [(Value.int false 32 p0)]).run m =
      (fun v => ((Value.int false 32 v), m)) <$> Asm.bswap32 p0 := by
  rw [runOn_of_lookup (by decide) lookup_bswap32]
  exact bswap32_step _ p0 m

theorem bswap32_complete (p0 : BitVec 32) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun v => ((Value.int false 32 v), m)) <$> Asm.bswap32 p0)
      ((runOn program table "asm.bswap32" [(Value.int false 32 p0)]).run m) :=
  rel_of_eq (bswap32_run p0 m).symm

/-- `asm.divmod` makes no certified call: its AIR semantics equals the generated definition. -/
theorem divmod_run (p0 : BitVec 32) (p1 : BitVec 32) (m : Zig.Mem) :
    (runOn program table "asm.divmod" [(Value.int false 32 p0), (Value.int false 32 p1)]).run m =
      (fun v => ((Value.int false 64 v), m)) <$> Asm.divmod p0 p1 := by
  rw [runOn_of_lookup (by decide) lookup_divmod]
  exact divmod_step _ p0 p1 m

theorem divmod_complete (p0 : BitVec 32) (p1 : BitVec 32) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun v => ((Value.int false 64 v), m)) <$> Asm.divmod p0 p1)
      ((runOn program table "asm.divmod" [(Value.int false 32 p0), (Value.int false 32 p1)]).run m) :=
  rel_of_eq (divmod_run p0 p1 m).symm

/-- `asm.lzcnt64` makes no certified call: its AIR semantics equals the generated definition. -/
theorem lzcnt64_run (p0 : BitVec 64) (m : Zig.Mem) :
    (runOn program table "asm.lzcnt64" [(Value.int false 64 p0)]).run m =
      (fun v => ((Value.int false 64 v), m)) <$> Asm.lzcnt64 p0 := by
  rw [runOn_of_lookup (by decide) lookup_lzcnt64]
  exact lzcnt64_step _ p0 m

theorem lzcnt64_complete (p0 : BitVec 64) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun v => ((Value.int false 64 v), m)) <$> Asm.lzcnt64 p0)
      ((runOn program table "asm.lzcnt64" [(Value.int false 64 p0)]).run m) :=
  rel_of_eq (lzcnt64_run p0 m).symm

/-- `asm.popcnt64` makes no certified call: its AIR semantics equals the generated definition. -/
theorem popcnt64_run (p0 : BitVec 64) (m : Zig.Mem) :
    (runOn program table "asm.popcnt64" [(Value.int false 64 p0)]).run m =
      (fun v => ((Value.int false 64 v), m)) <$> Asm.popcnt64 p0 := by
  rw [runOn_of_lookup (by decide) lookup_popcnt64]
  exact popcnt64_step _ p0 m

theorem popcnt64_complete (p0 : BitVec 64) (m : Zig.Mem) :
    Lean.Order.PartialOrder.rel ((fun v => ((Value.int false 64 v), m)) <$> Asm.popcnt64 p0)
      ((runOn program table "asm.popcnt64" [(Value.int false 64 p0)]).run m) :=
  rel_of_eq (popcnt64_run p0 m).symm

/-! ## The exported functions

`<f>_raw` is the theorem of `<f>` about the function before every Canon rewrite. By function:

* `asm.bswap32` raw: an equality
* `asm.divmod` raw: an equality
* `asm.lzcnt64` raw: an equality
* `asm.popcnt64` raw: an equality
-/

/-- `asm.bswap32` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_0 : Func :=
  { source_0 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 1, (.line 2)⟩,
    ⟨2, 0, (.asm "bswap %[ret]" false #[] #[{ constraint := "=r", name := "ret", ref := none }] #[{ constraint := "0", name := "x", ref := (some (.inst 0)) }])⟩,
    ⟨3, 1, (.line 2)⟩,
    ⟨4, 2, (.ret (.inst 2))⟩] }

/-- `asm.divmod` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_1 : Func :=
  { source_1 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 0, (.arg 1)⟩,
    ⟨2, 2, (.line 2)⟩,
    ⟨3, 3, .alloc⟩,
    ⟨4, 2, (.store (.inst 3) (.undef 0))⟩,
    ⟨5, 2, (.dbg (some "rem") (some (.inst 3)))⟩,
    ⟨6, 2, (.line 3)⟩,
    ⟨7, 0, (.asm "xorl %%edx, %%edx\n\tdivl %[b]" false #[] #[{ constraint := "={eax}", name := "q", ref := none }, { constraint := "=&{edx}", name := "r", ref := (some (.inst 3)) }] #[{ constraint := "{eax}", name := "a", ref := (some (.inst 0)) }, { constraint := "r", name := "b", ref := (some (.inst 1)) }])⟩,
    ⟨8, 2, (.dbg (some "q") (some (.inst 7)))⟩,
    ⟨9, 2, (.line 9)⟩,
    ⟨10, 0, (.load (.inst 3))⟩,
    ⟨11, 1, (.intCast false (.inst 10))⟩,
    ⟨12, 2, (.line 9)⟩,
    ⟨13, 1, (.shift .shl (.inst 11) (.int 4 (32 : Int)))⟩,
    ⟨14, 1, (.intCast false (.inst 7))⟩,
    ⟨15, 1, (.bit .or (.inst 13) (.inst 14))⟩,
    ⟨16, 2, (.line 9)⟩,
    ⟨17, 5, (.ret (.inst 15))⟩] }

/-- `asm.lzcnt64` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_2 : Func :=
  { source_2 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 1, (.line 2)⟩,
    ⟨2, 0, (.asm "lzcnt %[x], %[ret]" true #["cc"] #[{ constraint := "=r", name := "ret", ref := none }] #[{ constraint := "r", name := "x", ref := (some (.inst 0)) }])⟩,
    ⟨3, 1, (.line 2)⟩,
    ⟨4, 2, (.ret (.inst 2))⟩] }

/-- `asm.popcnt64` as exported, decoded (`normalizeCanonical`), before every rewrite. -/
noncomputable def raw_3 : Func :=
  { source_3 with body :=
    #[⟨0, 0, (.arg 0)⟩,
    ⟨1, 1, (.line 2)⟩,
    ⟨2, 0, (.asm "popcnt %[x], %[ret]" false #[] #[{ constraint := "=r", name := "ret", ref := none }] #[{ constraint := "r", name := "x", ref := (some (.inst 0)) }])⟩,
    ⟨3, 1, (.line 2)⟩,
    ⟨4, 2, (.ret (.inst 2))⟩] }

/-- The exported program. -/
def rawProgram : Program := { program with funcs := #[raw_0, raw_1, raw_2, raw_3] }

instance : Models rawProgram := .empty rfl

/-- The two programs differ in the bodies of their functions only. -/
theorem rawShells : program.funcs.toList.map shell = rawProgram.funcs.toList.map shell := rfl

theorem rawAlike : Alike rawProgram program :=
  .of_shells rawShells rfl (.inl rfl)

/-- The steps from `raw_0` to `source_0`. -/
def rawSteps_0 : List Step := [(.rename (.node (.node .nil 0 0 (.node .nil 1 3 .nil)) 2 1 (.node .nil 3 4 (.node .nil 4 2 .nil))) (.node (.node .nil 0 0 (.node .nil 1 2 .nil)) 2 4 (.node .nil 3 1 (.node .nil 4 3 .nil))) 5)]

/-- The steps from `raw_1` to `source_1`. -/
def rawSteps_1 : List Step := [(.rename (.node (.node (.node (.node .nil 0 0 .nil) 1 1 (.node .nil 2 11 .nil)) 3 2 (.node (.node .nil 4 3 .nil) 5 12 (.node .nil 6 13 (.node .nil 7 4 .nil)))) 8 14 (.node (.node (.node .nil 9 15 .nil) 10 5 (.node .nil 11 6 (.node .nil 12 16 .nil))) 13 7 (.node (.node .nil 14 8 .nil) 15 9 (.node .nil 16 17 (.node .nil 17 10 .nil))))) (.node (.node (.node (.node .nil 0 0 .nil) 1 1 (.node .nil 2 3 .nil)) 3 4 (.node (.node .nil 4 7 .nil) 5 10 (.node .nil 6 11 (.node .nil 7 13 .nil)))) 8 14 (.node (.node (.node .nil 9 15 .nil) 10 17 (.node .nil 11 2 (.node .nil 12 5 .nil))) 13 6 (.node (.node .nil 14 8 .nil) 15 9 (.node .nil 16 12 (.node .nil 17 16 .nil))))) 18)]

/-- The steps from `raw_2` to `source_2`. -/
def rawSteps_2 : List Step := [(.rename (.node (.node .nil 0 0 (.node .nil 1 3 .nil)) 2 1 (.node .nil 3 4 (.node .nil 4 2 .nil))) (.node (.node .nil 0 0 (.node .nil 1 2 .nil)) 2 4 (.node .nil 3 1 (.node .nil 4 3 .nil))) 5)]

/-- The steps from `raw_3` to `source_3`. -/
def rawSteps_3 : List Step := [(.rename (.node (.node .nil 0 0 (.node .nil 1 3 .nil)) 2 1 (.node .nil 3 4 (.node .nil 4 2 .nil))) (.node (.node .nil 0 0 (.node .nil 1 2 .nil)) 2 4 (.node .nil 3 1 (.node .nil 4 3 .nil))) 5)]

set_option maxHeartbeats 664000 in
set_option cbv.maxSteps 760000 in
set_option maxRecDepth 7300 in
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
    Walk.everyBody (callsTo false []) raw_3.body.toList = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cbv

theorem raw_bound_0 : Bound .eq raw_0 source_0 :=
  Step.bound_of_chain _ _ raw_steps_0.2.1 rfl

theorem raw_bound_1 : Bound .eq raw_1 source_1 :=
  Step.bound_of_chain _ _ raw_steps_0.2.2.2.2.1 rfl

theorem raw_bound_2 : Bound .eq raw_2 source_2 :=
  Step.bound_of_chain _ _ raw_steps_0.2.2.2.2.2.2.2.1 rfl

theorem raw_bound_3 : Bound .eq raw_3 source_3 :=
  Step.bound_of_chain _ _ raw_steps_0.2.2.2.2.2.2.2.2.2.2.1 rfl

theorem rawRefs : _root_.Air2Lean.Eval.refs program.funcs = _root_.Air2Lean.Eval.refs rawProgram.funcs :=
  refs_of_shells rawShells

-- The exported program's step policy.
theorem rawPolicies_row_0 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_0
    ⟨1, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_1 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_1
    ⟨0, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_2 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_2
    ⟨2, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_row_3 : _root_.Air2Lean.Eval.Row policies_codes (_root_.Air2Lean.Eval.refs program.funcs) raw_3
    ⟨3, false, false, false, false, [], [], []⟩ :=
  _root_.Air2Lean.Eval.row_of .nil (by decide +kernel)

theorem rawPolicies_all : _root_.Air2Lean.Eval.Rows policies_codes (_root_.Air2Lean.Eval.refs program.funcs) rawProgram.funcs.toList policies_rows :=
  ⟨rawPolicies_row_0, rawPolicies_row_1, rawPolicies_row_2, rawPolicies_row_3, trivial⟩

theorem rawPolicies : rawProgram.tickPolicies =
    #[("asm.bswap32", { loop := false, entry := false, frame := false }),
      ("asm.divmod", { loop := false, entry := false, frame := false }),
      ("asm.lzcnt64", { loop := false, entry := false, frame := false }),
      ("asm.popcnt64", { loop := false, entry := false, frame := false })] :=
  _root_.Air2Lean.Eval.tickPolicies_of policies_order rawRefs rawPolicies_all
    (by decide +kernel) (by decide +kernel) rfl policies_table

theorem rawFuncs_names : (rawProgram.funcs.toList.map (·.name)).Nodup := names_of_shells rawShells policies_names

theorem rawLookup_0 : rawProgram.lookup "asm.bswap32" = some raw_0 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 0 rfl rfl
theorem rawTick_0 : rawProgram.tickPolicy "asm.bswap32" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 0 rfl
theorem rawLookup_1 : rawProgram.lookup "asm.divmod" = some raw_1 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 1 rfl rfl
theorem rawTick_1 : rawProgram.tickPolicy "asm.divmod" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 1 rfl
theorem rawLookup_2 : rawProgram.lookup "asm.lzcnt64" = some raw_2 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 2 rfl rfl
theorem rawTick_2 : rawProgram.tickPolicy "asm.lzcnt64" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 2 rfl
theorem rawLookup_3 : rawProgram.lookup "asm.popcnt64" = some raw_3 :=
  _root_.Air2Lean.Eval.lookup_of_place rawFuncs_names 3 rfl rfl
theorem rawTick_3 : rawProgram.tickPolicy "asm.popcnt64" = ⟨false, false, false⟩ :=
  _root_.Air2Lean.Program.tickPolicy_of_tickPolicies rawPolicies 3 rfl

def rawNames_eq : Table := ["asm.bswap32", "asm.divmod", "asm.lzcnt64", "asm.popcnt64"]

def rawCalled_eq : Table := rawNames_eq

theorem raw_run_eq {n : String} (hn : n ∈ rawNames_eq) (args : List Value) :
    (run rawProgram n args) = (run program n args) :=
  have h : Linked .eq rawProgram program rawNames_eq := ⟨⟨raw_0, source_0, rawLookup_0, lookup_bswap32, raw_bound_0.mono (by decide)⟩, ⟨⟨raw_1, source_1, rawLookup_1, lookup_divmod, raw_bound_1.mono (by decide)⟩, ⟨⟨raw_2, source_2, rawLookup_2, lookup_lzcnt64, raw_bound_2.mono (by decide)⟩, ⟨⟨raw_3, source_3, rawLookup_3, lookup_popcnt64, raw_bound_3.mono (by decide)⟩, trivial⟩⟩⟩⟩
  run_linked (r := .eq) (called := rawCalled_eq) h rawAlike (samePolicy_of ⟨rawTick_0.trans tick_bswap32.symm, ⟨rawTick_1.trans tick_divmod.symm, ⟨rawTick_2.trans tick_lzcnt64.symm, ⟨rawTick_3.trans tick_popcnt64.symm, trivial⟩⟩⟩⟩)
    (closed_of_calls ⟨⟨raw_0, false, _, rawLookup_0, raw_steps_0.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_1, false, _, rawLookup_1, raw_steps_0.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_2, false, _, rawLookup_2, raw_steps_0.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨raw_3, false, _, rawLookup_3, raw_steps_0.2.2.2.2.2.2.2.2.2.2.2, .inl rfl, by decide +kernel⟩, trivial⟩⟩⟩⟩)
    (closed_of_calls ⟨⟨source_0, false, _, lookup_bswap32, raw_steps_0.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_1, false, _, lookup_divmod, raw_steps_0.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_2, false, _, lookup_lzcnt64, raw_steps_0.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_3, false, _, lookup_popcnt64, raw_steps_0.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, trivial⟩⟩⟩⟩)
    (fun _ h => .inl h) hn args

theorem rawClosedTable : Closed program table (table ++ []) = true :=
  closed_of_calls ⟨⟨source_0, false, _, lookup_bswap32, raw_steps_0.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_1, false, _, lookup_divmod, raw_steps_0.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_2, false, _, lookup_lzcnt64, raw_steps_0.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, ⟨⟨source_3, false, _, lookup_popcnt64, raw_steps_0.2.2.2.2.2.2.2.2.2.1, .inl rfl, by decide +kernel⟩, trivial⟩⟩⟩⟩

/-- `asm.bswap32`, as exported. -/
theorem bswap32_raw (p0 : BitVec 32) (m : Zig.Mem) :
    (run rawProgram "asm.bswap32" [(Value.int false 32 p0)]).run m =
      (fun v => ((Value.int false 32 v), m)) <$> Asm.bswap32 p0 := by
  have h : (run program "asm.bswap32" [(Value.int false 32 p0)]).run m =
      (fun v => ((Value.int false 32 v), m)) <$> Asm.bswap32 p0 := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact bswap32_run p0 m
  rw [raw_run_eq (n := "asm.bswap32") (by decide) [(Value.int false 32 p0)]]
  exact h

/-- `asm.divmod`, as exported. -/
theorem divmod_raw (p0 : BitVec 32) (p1 : BitVec 32) (m : Zig.Mem) :
    (run rawProgram "asm.divmod" [(Value.int false 32 p0), (Value.int false 32 p1)]).run m =
      (fun v => ((Value.int false 64 v), m)) <$> Asm.divmod p0 p1 := by
  have h : (run program "asm.divmod" [(Value.int false 32 p0), (Value.int false 32 p1)]).run m =
      (fun v => ((Value.int false 64 v), m)) <$> Asm.divmod p0 p1 := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact divmod_run p0 p1 m
  rw [raw_run_eq (n := "asm.divmod") (by decide) [(Value.int false 32 p0), (Value.int false 32 p1)]]
  exact h

/-- `asm.lzcnt64`, as exported. -/
theorem lzcnt64_raw (p0 : BitVec 64) (m : Zig.Mem) :
    (run rawProgram "asm.lzcnt64" [(Value.int false 64 p0)]).run m =
      (fun v => ((Value.int false 64 v), m)) <$> Asm.lzcnt64 p0 := by
  have h : (run program "asm.lzcnt64" [(Value.int false 64 p0)]).run m =
      (fun v => ((Value.int false 64 v), m)) <$> Asm.lzcnt64 p0 := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact lzcnt64_run p0 m
  rw [raw_run_eq (n := "asm.lzcnt64") (by decide) [(Value.int false 64 p0)]]
  exact h

/-- `asm.popcnt64`, as exported. -/
theorem popcnt64_raw (p0 : BitVec 64) (m : Zig.Mem) :
    (run rawProgram "asm.popcnt64" [(Value.int false 64 p0)]).run m =
      (fun v => ((Value.int false 64 v), m)) <$> Asm.popcnt64 p0 := by
  have h : (run program "asm.popcnt64" [(Value.int false 64 p0)]).run m =
      (fun v => ((Value.int false 64 v), m)) <$> Asm.popcnt64 p0 := by
    rw [← runOn_eq_run rawClosedTable (by decide) _ (by decide +kernel)]
    exact popcnt64_run p0 m
  rw [raw_run_eq (n := "asm.popcnt64") (by decide) [(Value.int false 64 p0)]]
  exact h

end Asm.AirCert
