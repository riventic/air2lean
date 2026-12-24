import TryLifetimes.V0_16_0.HeapGen
import ZigLean.Sep.Alloc.TryRegion
import ZigLean.Sep.Alloc.Wrappers
import ZigLean.Sep.Iface.Dispatch
import ZigLean.Sep.Core.Room
import ZigLean.Sep.Fsym.Auto
import ZigLean.Sep.Mem.Block

/-!
# The heap union of `try_lifetimes.zig` for every allocator (L04)

`freeOnError` and `danglingPayload` over the translated `std.mem.Allocator` wrappers
(`HeapGen.lean`: `--allocator-model translated`, the vtable's entries are the environment's,
premise EXT-05). `mem.Allocator.create(Failure!u8)` casts the granted bytes to the union and
`destroy` casts it back; the translator admits both casts over the compilation's error numbering
(`docs/air-json.md` §Error table).

The theorems assume only the allocator contract `CAllocSpec` of the environment's allocator, with
any invariant `I`, fee `φ` and placement:

* `freeOnError_spec`: on success the value, on error the error that the pointer `try` captured
  before the `errdefer` freed the union, or `error.OutOfMemory`; on every path the grant went back
  to the allocator (its state `I.own` and the fee are all that is left);
* `danglingPayload_spec`: the payload pointer it returns comes with no memory: the union went back
  to the allocator before the caller can read. So no rule reads through it: `readDangling`'s
  illegal read is `readDangling_illegal` (`Lifetimes.lean`), and what a concrete allocator leaves
  behind the pointer is not the contract's business.

The generated code is walked by `fsym`: the union in the grant's bytes by the rules of
`ZigLean/Sep/Alloc/TryRegion.lean`. Written for 0.17.1; the other versions' modules are this one
renamed (`scripts/fixtures.py instance`).
-/

namespace TryLifetimes.V0_16_0.HeapUnion

open Zig Zig.FAssn Heap

/-- The alignment argument of the generated entries, from its log2. -/
def al (k : Nat) : mem_Alignment := ⟨BitVec.ofNat 6 k⟩

variable [Ext]

/-- The environment's allocator entries: `Ext.call0` (`alloc`) and `Ext.call1` (`free`); `e`'s
`resize` and `remap`, which the program never calls. -/
def env (e : AllocEnv Tgt) : AllocEnv Tgt :=
  { e with
    alloc := fun f a => Ext.call0 f a.1 a.2.1 (al a.2.2.1) a.2.2.2
    free := fun f a => Ext.call1 f a.1 a.2.1 (al a.2.2.1) a.2.2.2 }

variable (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac)

set_option maxRecDepth 20000 in
/-- `create(Failure!u8)`: a grant of the union's 4 bytes, or `error.OutOfMemory`. -/
theorem create_spec (hfit : I.fits (4 : BitVec 64).toNat 1)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain)
      (mem_Allocator_create__anon_abe9203364af ⟨ctx, vtp⟩)
      (fun r => I.own ⋆ (I.allocResult 1 4 φ r ⋆ vtR vtp fns.toList) ⋆ plain) := by
  fsym [CAllocSpec.alloc h]

set_option maxRecDepth 20000 in
/-- `destroy` of the union: its grant, whatever bytes it holds, goes back for its fee. -/
theorem destroy_spec (p : Ptr) (bs : Array Byte) (hbs : bs.size = 4)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.granted p 1 φ bs ⋆ vtR vtp fns.toList))
      (mem_Allocator_destroy__anon_0eb755c770d7 ⟨ctx, vtp⟩ p)
      (fun _ => I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList)) := by
  unfold mem_Allocator_destroy__anon_0eb755c770d7
  fsym [CAllocSpec.free' h]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- **`freeOnError` for every allocator**: the value, or the error captured before the cleanup
freed the union, or `error.OutOfMemory`; the union's grant is back on every path. -/
theorem freeOnError_spec (v : BitVec 8) (fail : Bool) (hfit : I.fits (4 : BitVec 64).toNat 1)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain) (freeOnError ⟨ctx, vtp⟩ v fail)
      (fun r => ⟪r = .error "OutOfMemory" ∨ r = if fail then .error "Bad" else .ok v⟫ ⋆
        (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain)) := by
  cases fail <;>
    fsym [create_spec ctx vtp fns I e φ hfit h, destroy_spec ctx vtp fns I e φ (h := h)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- **`danglingPayload` for every allocator**: whatever it returns, the union is the allocator's
again; a returned payload pointer comes with no memory. -/
theorem danglingPayload_spec (v : BitVec 8) (hfit : I.fits (4 : BitVec 64).toNat 1)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain) (danglingPayload ⟨ctx, vtp⟩ v)
      (fun r => ⟪r = .error "OutOfMemory" ∨ ∃ p, r = .ok p⟫ ⋆
        (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain)) := by
  fsym [create_spec ctx vtp fns I e φ hfit h, destroy_spec ctx vtp fns I e φ (h := h)]
  exact .inr ⟨_, rfl⟩

end TryLifetimes.V0_16_0.HeapUnion
