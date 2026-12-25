import ZigLean.Sep.Os.Mmap
import ZigLean.Sep.Core.Const
import ZigLean.Sep.Atomic.AtomicPtr
import ZigLean.Sep.Fsym.AutoRules

/-!
# The page allocator's invariant over full-state resources (both targets)

The token and the invariant of the translated `std.heap.PageAllocator` (`PageSpec.lean` for
x86_64-linux, `PageSpecMacos.lean` for aarch64-macos; `PageAlloc.lean` and `PageAllocMacos.lean`
with `alloc`), for a page size `P`. Only definitions: the proofs are the general symbolic
executor `fsym`
(`docs/proof-automation.md`), which walks the generated code down to the OS mapping primitives
(`ZigLean/Sep/Os/Mmap.lean`, premise OSM-01).

A grant of `n` bytes at `p` is the start of the live range of a mapping (kind `.mapped p.off`)
that ends at the grant's page end (`S = p.off + alignUp n P`); addresses are page-aligned. The
token owns

* the rest of the grant's last page (`tail`, the bytes `[n, S)`),
* the authority over the mapping's extent with the fraction `qa` that the grant's extent share
  `q` leaves (`qa + q = 1`): `free` gets the full extent back and unmaps the whole mapping,
  `resize` cuts the mapping's tail, `remap` moves it (`mremap`),
* the knowledge of the mapping's address (`known`): `@intFromPtr` of the grant needs no byte,
* the claim on the mapping's bytes from the grant's end on (`[p.off + n, p.off + 2^64)`; minted with
  the mapping, `FTotalTriple.mmapC`): a growth in place takes the new bytes' claim from it, a
  shrink gives the cut bytes' claim back, `remap` hands the whole claim to `mremap`
  (`FTotalTriple.mremapMoveC`).

`fits n k := n + 2^k + P ≤ 2^64` (the upstream overflows of `PageAllocator.map` and `realloc`,
`docs/alloc-page.md`).
-/

namespace AllocTranslated.PageTok

open Zig Zig.FAssn

/-- The page allocator's token of a grant of `n` bytes at `p` (module doc). The allocator charges
no fee (`FAllocInv.fee` is `emp`), so the token ignores it. -/
def ptok (P : Nat) (p : Ptr) (n _k A S : Nat) (K : BlockKind) (q _φ : Frac) : FAssn :=
  FAssn.ex fun b => FAssn.ex fun tail : Array Byte => FAssn.ex fun qa : Frac =>
    ⟪p.block = some b ∧ 0 ≤ p.off ∧ K = .mapped p.off.toNat ∧ S = p.off.toNat + alignUp n P ∧
      A % P = 0 ∧ p.off.toNat % P = 0 ∧ tail.size = alignUp n P - n ∧ n + P ≤ 2 ^ 64 ∧
      qa.add q = Frac.one ∧ 0 < q.val⟫ ⋆
    (up (regionIn (p.add n) A S K 1 tail) ⋆ (bauth b S K qa ⋆ (known b A ⋆ bclaim b (p.off.toNat + n) (p.off.toNat + claimEnd))))

/-- The block of `p` is dead (`dead`): what the page allocator's `free` tells about the freed
pointer, since it unmaps the whole mapping (`FTotalTriple.munmapWhole_dead`). -/
def deadOf (p : Ptr) : FAssn := FAssn.ex fun b => ⟪p.block = some b⟫ ⋆ dead b

/-- The page allocator's invariant for page size `P` and allocator state `own`; its `free` ends
the grant's block (`FAllocInv.freed`). -/
def pinv (P : Nat) (own : FAssn) : FAllocInv where
  own := own
  tok := ptok P
  fits n k := n + 2 ^ k + P ≤ 2 ^ 64
  freed := deadOf
  freed_pers p := Persistent.ex fun _ => Persistent.sep Persistent.lift Persistent.dead

/-- The page allocator takes every request up to `n` bytes that its arithmetic does not
overflow (`FAllocInv.FitsUpTo`; the arena's child at `n = 2 ^ 63`, `k = 3`). -/
theorem pinv_fitsUpTo {P : Nat} {own : FAssn} {n k : Nat} (h : n + 2 ^ k + P ≤ 2 ^ 64) :
    (pinv P own).FitsUpTo n k :=
  fun m hm => show m + 2 ^ k + P ≤ 2 ^ 64 by omega

/-! ## The allocator state of `alloc`: the hint word (both targets) -/

/-- `PageAllocator`'s hint word `addr_hint` (global block 0 of both targets' translations). -/
abbrev hint : Ptr := ⟨some 0, 0⟩

/-- What the allocator knows of the hinted mapping, for page size `P`: its block's address, with
the hinted address page-aligned. -/
def HintKn (P : Nat) : Option Ptr → FAssn
  | none => FAssn.emp
  | some h => FAssn.ex fun b => FAssn.ex fun A : Nat =>
      ⟪h.block = some b ∧ 0 ≤ h.off ∧ (A + h.off.toNat) % P = 0⟫ ⋆ known b A

/-- The alignment fact of `HintKn` at 4 KiB pages is the fact the x86_64-linux state had before
it was stated for every page size (`((A : Int) + h.off) % 4096 = 0`), for an offset `0 ≤ o`. -/
theorem hintAligned_iff (A : Nat) (o : Int) (h0 : 0 ≤ o) :
    (A + o.toNat) % 4096 = 0 ↔ ((A : Int) + o) % 4096 = 0 := by
  omega

/-- **`HintKn 4096` is the former x86_64-linux knowledge**, as an equation of assertions: the
restatement over the page size changed no statement that uses it (`PageAlloc.own`). -/
theorem HintKn_linux_eq (h : Ptr) :
    HintKn 4096 (some h) = FAssn.ex fun b => FAssn.ex fun A : Nat =>
      ⟪h.block = some b ∧ 0 ≤ h.off ∧ ((A : Int) + h.off) % 4096 = 0⟫ ⋆ known b A := by
  have e : ∀ b (A : Nat), (h.block = some b ∧ 0 ≤ h.off ∧ (A + h.off.toNat) % 4096 = 0) =
      (h.block = some b ∧ 0 ≤ h.off ∧ ((A : Int) + h.off) % 4096 = 0) := fun b A =>
    propext ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, (hintAligned_iff A _ h2).mp h3⟩,
      fun ⟨h1, h2, h3⟩ => ⟨h1, h2, (hintAligned_iff A _ h2).mpr h3⟩⟩
  show (FAssn.ex fun b => FAssn.ex fun A : Nat =>
    ⟪h.block = some b ∧ 0 ≤ h.off ∧ (A + h.off.toNat) % 4096 = 0⟫ ⋆ known b A) = _
  simp only [e]

/-- The knowledge of a replaced hint is forgotten, whichever hint it was (code that never tests the
hint for null gives `fsym` no case split on it). -/
@[fsym_drop] theorem HintKn_drop {P : Nat} {h : Option Ptr} {R : FAssn} :
    EUpd (HintKn P h ⋆ R) R :=
  match h with
  | none => Auto.atom_eq (Zig.emp_sep_eq R)
  | some _ => Auto.eupd_ex_pre fun _ => Auto.eupd_ex_pre fun _ =>
      Auto.eupd_pre_eq (sep_assoc_eq _ _ _) (Auto.eupd_lift_pre fun _ => Auto.known_drop)

/-- The allocator state for page size `P`: the hint word with its atomic layout (`aptsE`, O3),
and the knowledge of its target (`known`, O1: the hinted mapping may be unmapped).
`docs/alloc-page.md`. The first part follows from `HintKn` (a hint is null or has a block). It is
stated for the `cmpxchg` on the hint, whose expected pointer must not be `undefined`: the `map` of
Zig 0.14.1 and 0.15.2 never tests the hint for null, so no case split gives the fact there. -/
def hown (P : Nat) : FAssn := FAssn.ex fun h : Option Ptr =>
  ⟪AtomicPtrVal.isUndef h = false⟫ ⋆ aptsE hint h ⋆ HintKn P h

end AllocTranslated.PageTok
