import Proofs.Layout.Cases
import ZigLean.Sep.Full.AutoAll
import ZigLean.Simp

/-!
# The Layout union theorems for each golden case with its own translation

The triples of `Proofs/Layout/Mem.lean`, with the same statements, over the committed module of
each golden case whose translation is not the public one (0.14.1: `setNum` stores the payload
before the tag; 0.17.1: the tag's and the integers' extended encodings). `fsym` walks each case's
own code with the library's tagged-union laws (`ZigLean/Sep/Full/Tagged.lean`), derived from that
case's generated `Num` (ledger #layout-types-case).
-/

open Zig Zig.Full FAssn

namespace Layout.CaseContracts.V0_14_1.H_6c696e7578

open Layout.Gen.V0_14_1.H_6c696e7578

theorem numInt_spec (p : Ptr) (x : BitVec 32) :
    FTotalTriple (up (pts p 4 (Num.int x))) (numInt p)
      (fun r => ⟪r = x⟫ ⋆ up (pts p 4 (Num.int x))) := by
  fsym

theorem setNum_spec (p : Ptr) (n : Num) (x : BitVec 32) :
    FTotalTriple (up (pts p 4 n)) (setNum p true x) (fun _ => up (pts p 4 (Num.int x))) := by
  fsym

theorem bump_ok_spec (p : Ptr) (x : BitVec 8) :
    FTotalTriple (up (pts p 2 (Except.ok x : Except ErrName (BitVec 8)))) (bump p)
      (fun _ => up (pts p 2 (Except.ok (x + 1) : Except ErrName (BitVec 8)))) := by
  fsym

end Layout.CaseContracts.V0_14_1.H_6c696e7578

namespace Layout.CaseContracts.V0_15_2.H_6c696e7578

open Layout.Gen.V0_15_2.H_6c696e7578

theorem numInt_spec (p : Ptr) (x : BitVec 32) :
    FTotalTriple (up (pts p 4 (Num.int x))) (numInt p)
      (fun r => ⟪r = x⟫ ⋆ up (pts p 4 (Num.int x))) := by
  fsym

theorem setNum_spec (p : Ptr) (n : Num) (x : BitVec 32) :
    FTotalTriple (up (pts p 4 n)) (setNum p true x) (fun _ => up (pts p 4 (Num.int x))) := by
  fsym

theorem bump_ok_spec (p : Ptr) (x : BitVec 8) :
    FTotalTriple (up (pts p 2 (Except.ok x : Except ErrName (BitVec 8)))) (bump p)
      (fun _ => up (pts p 2 (Except.ok (x + 1) : Except ErrName (BitVec 8)))) := by
  fsym

end Layout.CaseContracts.V0_15_2.H_6c696e7578

namespace Layout.CaseContracts.V0_17_1.H_6c696e7578

open Layout.Gen.V0_17_1.H_6c696e7578

theorem numInt_spec (p : Ptr) (x : BitVec 32) :
    FTotalTriple (up (pts p 4 (Num.int x))) (numInt p)
      (fun r => ⟪r = x⟫ ⋆ up (pts p 4 (Num.int x))) := by
  fsym

theorem setNum_spec (p : Ptr) (n : Num) (x : BitVec 32) :
    FTotalTriple (up (pts p 4 n)) (setNum p true x) (fun _ => up (pts p 4 (Num.int x))) := by
  fsym

theorem bump_ok_spec (p : Ptr) (x : BitVec 8) :
    FTotalTriple (up (pts p 2 (Except.ok x : Except ErrName (BitVec 8)))) (bump p)
      (fun _ => up (pts p 2 (Except.ok (x + 1) : Except ErrName (BitVec 8)))) := by
  fsym

end Layout.CaseContracts.V0_17_1.H_6c696e7578
