import ZigLean.Sep.Fsym.AutoAll

/-!
# Atomic loads and stores at plain owned bytes (`ZigLean/Sep/Atomic/AtomicBytes.lean`)

`fsym` walks an atomic load or store of any width at a region of plain bytes, in a sequential
proof, a thread and a concurrent call, and reads a part of a stored integer
(`regionLoadDecode`, `decode_extract_encode_bitVec`).
-/

namespace Zig.SepAuto.AtomicBytes

open FAssn

variable {p : Ptr} {A S : Nat} {K : BlockKind} {bs : Array Byte}

/-- A byte and a half of an integer that a plain store wrote. -/
example (hs : bs.size = 4) (x : BitVec 32) :
    FTriple (up (regionIn p A S K 4 bs))
      (do
        Zig.store 4 p x
        let a ← Zig.load (BitVec 8) 1 (p.elem 1 (3 : BitVec 64))
        let b ← Zig.load (BitVec 16) 1 (p.add 2)
        let c ← Zig.load (BitVec 8) 1 p
        pure (a, b, c))
      (fun r => ⟪r = (x.extractLsb' 24 8, x.extractLsb' 16 16, x.extractLsb' 0 8)⟫ ⋆
        up (regionIn p A S K 4 (writeBytes bs 0 (Enc.encode x)))) := by
  fsym

/-- An atomic store at 32 bits, its bytes read plainly and the word atomically. -/
example (hs : bs.size = 4) (x : BitVec 32) (ord ord' : AtomicOrder) :
    FTriple (up (regionIn p A S K 4 bs))
      (do
        Zig.atomicStoreAt 0 ord 4 p x
        let a ← Zig.load (BitVec 8) 1 (p.elem 1 (3 : BitVec 64))
        let w ← Zig.atomicLoadAt (n := 32) 0 ord' 4 p
        pure (a, w))
      (fun r => ⟪r = (x.extractLsb' 24 8, x)⟫ ⋆
        up (regionIn p A S K 4 (writeBytes bs 0 (Enc.encode x)))) := by
  fsym

/-- At byte `8` of a larger region, in a thread: the region stays whole. -/
example (hs : bs.size = 24) (x : BitVec 16) (ord : AtomicOrder) :
    FTTriple (up (regionIn p A S K 8 bs)) (Zig.atomicStoreAt 0 ord 2 (p.add 8) x)
      (fun _ => up (regionIn p A S K 8 (writeBytes bs 8 (Enc.encode x)))) := by
  fsym

section Conc

variable {Tgt : Type}

/-- In a concurrent call: the oracle's pick is the one option of an owned word. -/
example (hs : bs.size = 8) (x : BitVec 32) (y : BitVec 8) :
    CTriple (up (regionIn p A S K 8 bs))
      ((do
        atomicStoreC .release 4 (p.add 4) x
        atomicStoreC .seqCst 1 p y
        let a ← atomicLoadC (n := 32) .acquire 4 (p.add 4)
        pure a : CM Tgt Unit (BitVec 32)).run' ())
      (fun r => ⟪r = x⟫ ⋆ up (regionIn p A S K 8
        (writeBytes (writeBytes bs 4 (Enc.encode x)) 0 (Enc.encode y)))) := by
  fsym

/-- An op at an owned word whose pointer is a variable: the rules about byte `k` of a region (`p.add k`) do
not fit its pick, which is compared argument by argument, not by unfolding the count of its choices. -/
example (v x : BitVec 64) :
    CTriple (apts p v)
      ((do
        atomicStoreC .release 8 p x
        atomicLoadC (n := 64) .acquire 8 p : CM Tgt Unit (BitVec 64)).run' ())
      (fun r => ⟪r = x⟫ ⋆ apts p x) := by
  fsym

include Tgt p in
set_option linter.unusedVariables false in
/-- Rejected: the word at `p` is not the one that the op writes. -/
example (q : Ptr) (v x : BitVec 64) : True := by
  fail_if_success
    have : CTriple (apts p v)
        ((atomicStoreC .release 8 q x : CM Tgt Unit Unit).run' ()) (fun _ => apts p v) := by
      fsym
      done
  trivial

end Conc

end Zig.SepAuto.AtomicBytes
