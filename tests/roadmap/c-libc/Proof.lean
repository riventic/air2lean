import CLibc.Inv
import ZigLean.Sep.Full.AutoAll

/-! The libc calls of `strfns.c` that run one loop, in the full-state framework, on the translations
of their definitions (compiler_rt, Zig 0.17.1): `memcmp` and `strlen`. `fsym` walks each loop with
the invariant, measure and exit post that `air2lean-invgen` generated for it (`CLibc/Inv.lean`,
the prefix family, docs/invariant-synthesis.md). -/

namespace CLibc.Proof

open Zig Zig.Full Zig.Full.FAssn CLibc

/-- compiler_rt's `memcmp`: 0 if the first `n` bytes agree, else the difference of the first two
bytes that differ (as unsigned bytes), a `c_int` with that sign. -/
theorem memcmp_total (p q : Ptr) (n : BitVec 64) (as bs : List (BitVec 8))
    (ha : n.toNat ≤ as.length) (hb : n.toNat ≤ bs.length) :
    FTotalTriple (up (arr p as) ⋆ up (arr q bs) ⋆ plain) (compiler_rt_compiler_rt_memcmp p q n)
      (fun r => ⟪(n.toNat ≤ prefixLen (fun k v => bs[k]? = some v) as ∧ r.toInt = 0) ∨
          (prefixLen (fun k v => bs[k]? = some v) as < n.toNat ∧
            r.toInt = ((as.getD (prefixLen (fun k v => bs[k]? = some v) as) 0).toNat : Int) -
              ((bs.getD (prefixLen (fun k v => bs[k]? = some v) as) 0).toNat : Int))⟫ ⋆
        up (arr p as) ⋆ up (arr q bs) ⋆ plain) := by
  unfold compiler_rt_compiler_rt_memcmp
  fsym

/-- compiler_rt's `strlen` of a C string: the number of bytes before the first 0. -/
theorem strlen_total (p : Ptr) (ws : List (BitVec 8))
    (hs : prefixLen (fun _ v => v ≠ (0 : BitVec 8)) ws < ws.length) :
    FTotalTriple (up (arr p ws) ⋆ plain) (compiler_rt_compiler_rt_strlen p)
      (fun r => ⟪r.toNat = prefixLen (fun _ v => v ≠ (0 : BitVec 8)) ws⟫ ⋆
        up (arr p ws) ⋆ plain) := by
  unfold compiler_rt_compiler_rt_strlen
  fsym

end CLibc.Proof
