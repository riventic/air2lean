import Publish.Ops
import Publish.V0_17_1.Gen
import ZigLean.Conc.RunResult

/-!
# `publishRead` of publish.zig, for every allocator and every schedule

The walks of the translated functions through the client's rules (`Publish/Ops.lean`), and the
results. The allocator is the environment's (premise EXT-05), any one that meets `CAllocSpec`, with
any invariant `I`, fee `φ` and context; the program starts in any memory with one thread that owns the
allocator (`Start`).

* `publishRead_spec`: every run that returns gives 0 or 42, and `main` has the allocator with all its
  memory back.
* `publishRead_safe`: no run gives an error: no data race, no use after free, no invalid free, no
  deadlock, no panic.

This file is the 0.17.1 instance; the other versions' are its copies with the version renamed
(`scripts/fixtures.py instance`, check-publish.sh).
-/

open Zig Zig.Conc Zig.Conc.Proto Zig.PublishClient FAssn

namespace Publish.V0_17_1

/-- The producer's arguments: the allocator's context and vtable, and the slot. -/
def wOf : Tgt → Option (Ptr × Ptr × Ptr)
  | .producer (a, p) => some (a.ptr, a.vtable, p)

/-- The alignment argument of the generated entries, from its log2. -/
def al (k : Nat) : mem_Alignment := ⟨BitVec.ofNat 6 k⟩

variable [Ext]

/-- The environment's allocator entries: `Ext.call0` (`alloc`) and `Ext.call1` (`free`); `e`'s
`resize` and `remap`, which the program never calls. -/
def env (e : AllocEnv Tgt) : AllocEnv Tgt :=
  { e with
    alloc := fun f a => Ext.call0 f a.1 a.2.1 (al a.2.2.1) a.2.2.2
    free := fun f a => Ext.call1 f a.1 a.2.1 (al a.2.2.1) a.2.2.2 }

variable {ctx vtp : Ptr} {fns : VTableFns} {I : FAllocInv} {e : AllocEnv Tgt} {φ : Frac}

set_option maxRecDepth 20000 in
/-- `create(u32)`: a grant of 4 bytes, or `error.OutOfMemory`. -/
theorem create_spec (hfit : I.fits (4 : BitVec 64).toNat 2)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain)
      (mem_Allocator_create__anon_8f6a81b88324 ⟨ctx, vtp⟩)
      (fun r => I.own ⋆ (I.allocResult 2 4 φ r ⋆ vtR vtp fns.toList) ⋆ plain) := by
  fsym [CAllocSpec.alloc h]

set_option maxRecDepth 20000 in
/-- `destroy` of the allocation: its grant goes back for its fee. -/
theorem destroy_spec (p : Ptr) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (Alloc I φ vtp fns (some p) ⋆ (plain ⋆ Grant I φ p))
      (mem_Allocator_destroy__anon_7fa4accb9a56 ⟨ctx, vtp⟩ p)
      (fun _ => I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain) := by
  unfold mem_Allocator_destroy__anon_7fa4accb9a56 Alloc Grant
  fsym [CAllocSpec.free' h]

variable {b : BlockId} {G : ThreadId → Gh} {m : Mem} {r : Res} {d : Nat}

/-- The program's protocol: the slot is in block `b`. -/
abbrev P (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (φ : Frac) (b : BlockId) : Proto Tgt Gh :=
  proto I φ vtp fns wOf ctx b

variable (hfit : I.fits (4 : BitVec 64).toNat 2) (h : CAllocSpec (CVTable.env (env e) fns) ctx I)
include hfit h

/-- **`producer`**: it ends with the allocator, without the fee if it published an allocation. -/
theorem producer_wp (hr : Alloc I φ vtp fns none r)
    (hi : (P ctx vtp fns I φ b).inv (upd G 1 (r, .go)) m) (hc : m.current = 1) :
    (P ctx vtp fns I φ b).WP 1 (producer ⟨ctx, vtp⟩ ⟨some b, 0⟩)
      (fun _ G' m' _ => ∃ x r', (x = .go ∨ ∃ c, x = .sent c) ∧ Alloc I φ vtp fns x.out r' ∧
        (P ctx vtp fns I φ b).inv (upd G' 1 (r', x)) m') G m d := by
  unfold producer
  fsym [wp_call (create_spec hfit h), wp_fill, wp_publish]

end Publish.V0_17_1
