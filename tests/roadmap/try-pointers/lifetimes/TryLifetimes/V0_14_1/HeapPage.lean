import TryLifetimes.V0_14_1.HeapUnion
import ListsPage

/-!
# The heap union of `try_lifetimes.zig` over the translated `PageAllocator` (L04)

`HeapUnion.lean` proves `freeOnError` for every allocator that meets the contract, as partial
correctness, and `readDangling` has no such theorem. This file runs both over one real allocator:
the translated `std.heap.PageAllocator` (`tests/roadmap/alloc-translated`, `ListsPage.lean`: its
vtable, its start memory and its contract) is the environment of the open allocator parameter
(`page_spec`: nothing about it is assumed). The kernel computes each run from the program's memory
at start (`Sched.soloRun`):

* `freeOnError_ok`, `freeOnError_error`: the run returns the value, or the error that the pointer
  `try` captured before the `errdefer` freed the union, and no mapping stays live;
* `readDangling_illegal`: the read through the payload pointer of the freed union is a use after
  free;
* `readDangling_unsafe`: so no triple of `readDangling` holds for every allocator that meets the
  contract, whatever its postcondition. (An allocator may keep a freed block readable, as the
  `FixedBufferAllocator` does: `tests/roadmap/lists-fba`, `NotDead.lean`. The read is illegal for
  a client that knows only the contract, not under every allocator.)

Written for 0.17.1; the other versions' modules are this one renamed (`scripts/fixtures.py
instance`). The allocator is the retained translation of `alloc-translated` for all of them.
-/

namespace TryLifetimes.V0_14_1.HeapPage

open Zig Zig.FAssn Zig.Witness Heap HeapUnion AllocTranslated
open AllocTranslated.ListsPage (fns ctx vtp start fseq)

/-- The environment of the program: the page allocator's entries at `fns`, nothing elsewhere. -/
instance ext : Ext where
  call0 f c n a ra := if f = fns.alloc then
    (PageLinux.heap_PageAllocator_alloc c n ⟨a.bits⟩ ra).retarget PageThread.noTgt else throw .illegal
  call1 f c s a ra := if f = fns.free then
    (PageLinux.heap_PageAllocator_free c s ⟨a.bits⟩ ra).retarget PageThread.noTgt else throw .illegal

/-- The environment's `resize` and `remap` (the program never calls them). -/
def env0 : AllocEnv Tgt :=
  { AllocEnv.closed with
    resize := fun f a => if f = fns.resize then
      (PageConc.cvt.resize a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2).retarget PageThread.noTgt
      else throw .illegal
    remap := fun f a => if f = fns.remap then
      (PageConc.cvt.remap a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2).retarget PageThread.noTgt
      else throw .illegal }

/-- The environment's allocator at `fns` runs the translated `PageAllocator`, with its stops. -/
theorem env_runs : CVTable.env (env env0) fns = PageConc.cvt.retarget PageThread.noTgt := by
  simp only [CVTable.env, CVTable.retarget, env, env0, al, extCall, CVTable.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext <;> first | rfl | simp [ext, PageConc.cvt]

/-- **The translated `PageAllocator` meets the contract** of `HeapUnion.lean`'s theorems. -/
theorem page_spec : CAllocSpec (CVTable.env (env env0) fns) ctx PageAlloc.ainv :=
  CAllocSpec.env_retarget env_runs (PageAlloc.cvt_spec ctx)

/-- The run of `x` from the program's memory at start. -/
def run {α : Type} (x : ConcM Tgt α) : Option (Except Error (α × Mem)) :=
  ((Sched.soloRun 100 x).run (ListsPage.mem0 .fresh #[])).run

/-- `true` for a run that returns `r` in a memory without a live mapping. -/
def returnsFreed (r : Except ErrName (BitVec 8)) :
    Option (Except Error (Except ErrName (BitVec 8) × Mem)) → Bool
  | some (.ok (r', m)) => r' == r && m.blocks.all fun b =>
      match b.kind with | .mapped _ => !b.live | _ => true
  | _ => false

theorem freeOnError_ok : returnsFreed (.ok 7) (run (freeOnError ⟨ctx, vtp⟩ 7 false)) = true := by
  decide +kernel

/-- The `errdefer` frees the union after the pointer try captured the error. -/
theorem freeOnError_error :
    returnsFreed (.error "Bad") (run (freeOnError ⟨ctx, vtp⟩ 7 true)) = true := by
  decide +kernel

/-- The payload pointer of a freed union is dangling: the read is a use after free. -/
theorem readDangling_illegal : isIllegal (run (readDangling ⟨ctx, vtp⟩ 5)) = true := by
  decide +kernel

/-- A run of a client `c` over the page allocator that throws `.illegal` refutes every triple of
`c` over all allocators that meet the contract: the page allocator and the program's memory at start
meet the premises. `c` is a variable, so that the elaborator does not compute the run of a
concrete client (only the kernel does, in `hrun`). -/
theorem not_every {α : Type} {c : ∀ [Ext], mem_Allocator → ConcM Tgt α}
    (hrun : isIllegal (run (c ⟨ctx, vtp⟩)) = true) :
    ¬ ∀ [Ext] (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv) (e : AllocEnv Tgt) (φ : Frac),
      I.fits (4 : BitVec 64).toNat 1 → CAllocSpec (CVTable.env (env e) fns) ctx I →
      CTriple (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain) (c ⟨ctx, vtp⟩)
        (fun _ _ => True) := fun h => by
  obtain ⟨r, rF, hh, hp⟩ := start .fresh #[]
  refine ((@h ext ctx vtp fns _ env0 Frac.one ?_ page_spec).toSolo 100).not_illegal hh ?_
    (fseq .fresh #[]) (eq_of_isIllegal hrun)
  · show (4 : BitVec 64).toNat + 2 ^ 1 + PageSpec.P ≤ 2 ^ 64 ∧ 2 ^ 1 ≤ PageAlign.maxAlign
    decide
  · simpa [Lists.Client.pre, Lists.Alloc.fees, sepN, Zig.sep_emp_eq] using hp

/-- **No triple of `readDangling` holds for every allocator that meets the contract**, not even one
that claims nothing about the result: its run over the page allocator is `.illegal`. -/
theorem readDangling_unsafe : ¬ ∀ [Ext] (ctx vtp : Ptr) (fns : VTableFns) (I : FAllocInv)
    (e : AllocEnv Tgt) (φ : Frac), I.fits (4 : BitVec 64).toNat 1 →
    CAllocSpec (CVTable.env (env e) fns) ctx I →
    CTriple (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain) (readDangling ⟨ctx, vtp⟩ 5)
      (fun _ _ => True) :=
  not_every (c := fun a => readDangling a 5) readDangling_illegal

end TryLifetimes.V0_14_1.HeapPage
